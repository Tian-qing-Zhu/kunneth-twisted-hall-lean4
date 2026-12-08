/-
  DETERMINISTIC LEAN 4 META-AUDIT LIBRARY (v2).
  Provides compile-time commands used by `Paper/Verification/FinalAudit.lean` and
  the Python harness to enforce:
    1. Axiom hygiene (`#audit_axioms`) — fails elaboration if `sorryAx`, custom axioms,
       or compiler-trust axioms appear.
    2. Spec AST fingerprinting (`#dump_spec_fingerprint`) — emits canonical single-line
       type/value metadata from the compiled Lean environment for mechanical freeze checks.
    3. Transitive local-helper dependency extraction (`#dump_const_deps`) — walks private
       and helper declarations inside `Paper.` transitively so proof refactoring never
       triggers false "skipped lemma" warnings when cross-checked against `blueprint/dag.json`.
-/

import Lean

namespace Paper.Verification

open Lean Elab Command

/-- Standard Lean foundational axioms allowed in finalized paper proofs. -/
def allowedAxioms : Array Name :=
  #[``propext, ``Classical.choice, ``Quot.sound]

/--
  `#audit_axioms <decl>`
  Compile-time gate: collects all transitive axioms used by `<decl>` via
  `Lean.collectAxioms` and aborts compilation (`throwError`) if any axiom
  outside `allowedAxioms` is present.
-/
elab "#audit_axioms " id:ident : command => do
  let declName ← liftCoreM (realizeGlobalConstNoOverload id)
  let axioms ← collectAxioms declName
  let mut forbidden : Array Name := #[]
  for ax in axioms do
    if !allowedAxioms.contains ax then
      forbidden := forbidden.push ax
  if !forbidden.isEmpty then
    throwError m!"[AXIOM_AUDIT_FAIL] `{declName}` depends on forbidden axioms: {forbidden.toList}"
  let axiomsStr := ", ".intercalate (axioms.toList.map toString)
  logInfo m!"[AXIOM_AUDIT_OK] {declName} axioms=[{axiomsStr}]"

/--
  `#dump_spec_fingerprint <decl>`
  Emits single-line elaborated universe params, type expression, and definition value
  for `<decl>` for AST-level freeze verification.
-/
elab "#dump_spec_fingerprint " id:ident : command => do
  let declName ← liftCoreM (realizeGlobalConstNoOverload id)
  let env ← getEnv
  let some cinfo := env.find? declName
    | throwError m!"[FINGERPRINT_FAIL] Constant `{declName}` not found in environment."
  let typeStr := (toString cinfo.type).replace "\n" " "
  let valStr :=
    match cinfo.value? (allowOpaque := true) with
    | some v => (toString v).replace "\n" " "
    | none => "<no-value>"
  logInfo m!"[SPEC_FINGERPRINT] name={declName} | levels={cinfo.levelParams} | type={typeStr} | value={valStr}"

/-- Collect `Paper.*` and `KunnethPaper.*` constants referenced within up to `fuel` hops. -/
private def collectProjectDeps (env : Environment) (root : Name) (fuel : Nat := 4) : Array Name := Id.run do
  let mut visited : Array Name := #[root]
  let mut frontier : Array Name := #[root]
  let mut results : Array Name := #[]
  for _ in [:fuel] do
    let mut nextFrontier : Array Name := #[]
    for cur in frontier do
      if let some cinfo := env.find? cur then
        let mut used := cinfo.type.getUsedConstants
        if let some v := cinfo.value? (allowOpaque := true) then
          used := used ++ v.getUsedConstants
        for u in used do
          let s := u.toString
          let isProj := s.startsWith "Paper." || s.startsWith "KunnethPaper."
          if isProj && !visited.contains u then
            visited := visited.push u
            results := results.push u
            -- Only expand helper/local constants, stopping at other Proof theorems to preserve DAG granularity
            if !(s.startsWith "Paper.Proofs." && cur != root) then
              nextFrontier := nextFrontier.push u
    frontier := nextFrontier
  return results

/--
  `#dump_const_deps <decl>`
  Emits all `Paper.*` and `KunnethPaper.*` constants referenced by `<decl>` (including
  transitively through local helpers) for DAG cross-checking.
-/
elab "#dump_const_deps " id:ident : command => do
  let declName ← liftCoreM (realizeGlobalConstNoOverload id)
  let env ← getEnv
  if (env.find? declName).isNone then
    throwError m!"[DEPS_FAIL] Constant `{declName}` not found in environment."
  let deps := collectProjectDeps env declName 4
  let depsStr := ", ".intercalate (deps.toList.map toString)
  logInfo m!"[PROOF_DEPS] {declName} -> [{depsStr}]"

end Paper.Verification
