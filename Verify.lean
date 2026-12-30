import CapillaryBS

/-!
Run `lake build` and then `lake env lean Verify.lean` in the project directory.
The audit covers every declaration from the modules in `CapillaryBS`, including
private declarations.
-/

open Lean

private def sourceModules : IO NameSet := do
  let mut modules : NameSet := {}
  unless ← System.FilePath.pathExists "CapillaryBS.lean" do
    throw <| IO.userError "Run Verify.lean in the project directory."
  modules := modules.insert `CapillaryBS
  for path in (← System.FilePath.walkDir "CapillaryBS") do
    if path.extension == some "lean" then
      let stem := String.intercalate "." (path.withExtension "").components
      modules := modules.insert stem.toName
  return modules

private def isProjectModule (m : Name) : Bool :=
  (`CapillaryBS).isPrefixOf m

private def standardAxioms : List Name := [`propext, `Classical.choice, `Quot.sound]

/- Lean generates runtime implementations for recursive definitions and for
   constructor indices. The audit checks their axiom dependencies too. -/
private def isRuntimeImpl (env : Environment) (ci : ConstantInfo) : Bool := Id.run do
  let .defnInfo d := ci | return false
  if let some p := Compiler.isUnsafeRecName? d.name then
    let some original := env.find? p | return false
    return ci.isPartial && !original.isUnsafe && !original.isPartial
  let .str p "_impl" := d.name | return false
  return ci.isUnsafe && (isCtorIdxCore? env p).isSome && Compiler.getImplementedBy? env p == some d.name &&
    d.value.getUsedConstants.contains `getObjTagNat

run_cmd do
  let env ← getEnv
  let sources ← sourceModules
  let mut decls : Nat := 0
  let mut thms : Nat := 0
  let mut modules : Nat := 0
  let mut used : NameSet := {}
  for m in env.header.moduleNames do
    unless isProjectModule m do continue
    unless sources.contains m do throwError "Imported module {m} has no source"
    let some i := env.getModuleIdx? m | throwError "Missing module {m}"
    modules := modules + 1
    for ci in env.header.moduleData[i.toNat]!.constants do
      let n := ci.name
      if let .axiomInfo _ := ci then throwError "Project axiom {n}"
      if ci.isUnsafe || ci.isPartial then
        unless isRuntimeImpl env ci do throwError "Unsafe or partial declaration {n}"
        logInfo m!"Lean generated the runtime implementation {n}."
      if ci.type.hasSorry || (ci.value? true).any Expr.hasSorry then
        throwError "Incomplete declaration {n}"
      for ax in (← collectAxioms n) do
        unless standardAxioms.contains ax do throwError "Unexpected axiom {ax} in {n}"
        used := used.insert ax
      decls := decls + 1
      if ci.isTheorem then thms := thms + 1
  unless thms > 0 do throwError "No theorems found"
  logInfo m!"Checked {decls} declarations, including {thms} theorems, in {modules} modules."
  logInfo m!"Axioms used by the library: {used.toList}"
  for m in sources do
    unless (env.getModuleIdx? m).isSome do logError m!"Source module {m} was not imported"

private def inProject (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => false
  | some i =>
    let m := env.header.moduleNames[i.toNat]!
    isProjectModule m

/- Follow constants occurring in proof terms, including private results. -/
private partial def proofTerms (env : Environment) (n : Name)
    (seen : NameSet := {}) : NameSet := Id.run do
  if seen.contains n || !inProject env n then return seen
  let some ci := env.find? n | return seen
  let mut result := seen.insert n
  if let some term := ci.value? true then
    for d in term.getUsedConstants do
      result := proofTerms env d result
  return result

private def routes : List (Name × List Name) := [
  (`CapillaryBS.theorem_1_1_general,
   [`CapillaryBS.inequality_24,
    `CapillaryBS.body_functional,
    `CapillaryBS.legendre,
    `CapillaryBS.fenchel,
    `CapillaryBS.inequality_23,
    `CapillaryBS.inequality_22,
    `CapillaryBS.lemma_2_1,
    `CapillaryBS.euler,
    `CapillaryBS.weight_mid,
    `CapillaryBS.integral_weight,
    `CapillaryBS.PL.inequality,
    `CapillaryBS.mass_gauge,
    `CapillaryBS.mass_dual,
    `CapillaryBS.mass_model,
    `CapillaryBS.split_real,
    `CapillaryBS.gaussian,
    `CapillaryBS.equation_21,
    `CapillaryBS.lens_volume,
    `CapillaryBS.Dual.lemma_2_2,
    `CapillaryBS.Dual.lemma_2_3,
    `CapillaryBS.Dual.Angles.slope_range,
    `CapillaryBS.Dual.Angles.slope_strictMono,
    `CapillaryBS.Dual.Angles.preimage_data,
    `CapillaryBS.Dual.inverse_smooth,
    `CapillaryBS.Dual.strictConvexOn_V,
    `CapillaryBS.Dual.hessian_pos,
    `CapillaryBS.Dual.gradient_substitution]),
  (`CapillaryBS.theorem_1_1,
   [`CapillaryBS.affine_unconditional,
    `CapillaryBS.positive_of_symm,
    `CapillaryBS.surfacePolar_volume,
    `CapillaryBS.surfacePolar_eq,
    `CapillaryBS.Polar.volume_body,
    `CapillaryBS.cap_product,
    `CapillaryBS.inequality_24,
    `CapillaryBS.PL.equality,
    `CapillaryBS.PL.Triple.shift,
    `CapillaryBS.remove_constant,
    `CapillaryBS.diagonal_gauge,
    `CapillaryBS.equality_upper,
    `CapillaryBS.lemma_2_4,
    `CapillaryBS.Linear.diag_contact,
    `CapillaryBS.Linear.reflected_unconditional,
    `CapillaryBS.Linear.reflected_volume,
    `CapillaryBS.Linear.reflected_polar,
    `CapillaryBS.round_product,
    `CapillaryBS.round_iff]),
  (`CapillaryBS.theorem_1_2,
   [`CapillaryBS.generalBound,
    `CapillaryBS.inequality_24,
    `CapillaryBS.Linear.productBound,
    `CapillaryBS.Linear.theorem_1_2_of_bound,
    `CapillaryBS.Linear.second_formula,
    `CapillaryBS.Linear.second_nonpos,
    `CapillaryBS.Linear.local_max,
    `CapillaryBS.Linear.product_deriv,
    `CapillaryBS.Linear.product_second,
    `CapillaryBS.Linear.integrate_by_parts,
    `CapillaryBS.Linear.variation_cap,
    `CapillaryBS.Linear.psi_robin,
    `CapillaryBS.Linear.vol_second,
    `CapillaryBS.Linear.dual_second,
    `CapillaryBS.Linear.laplace_eq,
    `CapillaryBS.Linear.pull_neumann]),
  (`CapillaryBS.corollary_2_5,
   [`CapillaryBS.inequality_24,
    `CapillaryBS.Jensen.corollary_2_5,
    `CapillaryBS.Jensen.jensen_pow,
    `CapillaryBS.Jensen.jensen_log,
    `CapillaryBS.Jensen.integrated_jensen,
    `CapillaryBS.lens_unique,
    `CapillaryBS.mem_lens_of_support]),
  (`CapillaryBS.inequality_23_general,
   [`CapillaryBS.inequality_22,
    `CapillaryBS.lemma_2_1,
    `CapillaryBS.lintegral_weight,
    `CapillaryBS.legendre_density_bound]),
  (`CapillaryBS.Dual.lemma_2_2,
   [`CapillaryBS.Dual.contDiff_Vstar,
    `CapillaryBS.Dual.det_G_belt,
    `CapillaryBS.Dual.det_G_caps,
    `CapillaryBS.Dual.mongeAmpere_Vstar,
    `CapillaryBS.Dual.null_belt_image]),
  (`CapillaryBS.Dual.lemma_2_3,
   [`CapillaryBS.Dual.bijOn_DV,
    `CapillaryBS.Dual.Angles.onto,
    `CapillaryBS.Dual.Angles.image_upper,
    `CapillaryBS.Dual.det_DV_mul_det_F,
    `CapillaryBS.Dual.injOn_DV_strict,
    `CapillaryBS.Dual.strictConvexOn_V,
    `CapillaryBS.Dual.inverse_smooth,
    `CapillaryBS.Dual.hessian_pos]),
  (`CapillaryBS.cone_volume_body,
   [`CapillaryBS.surfaceGauss_inv,
    `CapillaryBS.Linear.volume_formula]),
  (`CapillaryBS.cone_volume_polar,
   [`CapillaryBS.surfacePolar_volume]),
  (`CapillaryBS.example_1,
   [`CapillaryBS.ExampleOne.supports,
    `CapillaryBS.ExampleOne.volume_lower,
    `CapillaryBS.ExampleOne.volume_limit,
    `CapillaryBS.ExampleOne.polar_lower,
    `CapillaryBS.ExampleOne.patch_support,
    `CapillaryBS.ExampleOne.polar_limit]),
  (`CapillaryBS.ExampleOne.regularity,
   [`CapillaryBS.ExampleOne.smooth_at_rim,
    `CapillaryBS.ExampleOne.energy_C11,
    `CapillaryBS.ExampleOne.contact_angle,
    `CapillaryBS.ExampleOne.support_point]),
  (`CapillaryBS.ellipse_geometry,
   [`CapillaryBS.Oblique.contact_angle,
    `CapillaryBS.Oblique.normal_range,
    `CapillaryBS.Oblique.strict_convexity,
    `CapillaryBS.Oblique.ellipse_support,
    `CapillaryBS.Oblique.normal_outward]),
  (`CapillaryBS.example_2,
   [`CapillaryBS.Oblique.example_2_via_integral,
    `CapillaryBS.Oblique.ellipse_area,
    `CapillaryBS.Oblique.ellipse_support,
    `CapillaryBS.Oblique.upper_asymptotic,
    `CapillaryBS.Oblique.estimate_3_1,
    `CapillaryBS.Oblique.g_decreasing,
    `CapillaryBS.Oblique.angular_arc,
    `CapillaryBS.Oblique.integral_growth,
    `CapillaryBS.Polar.volume_body_abs,
    `CapillaryBS.Oblique.symmetry_integral,
    `CapillaryBS.Oblique.full_arc_lower,
    `CapillaryBS.Oblique.half_arc_lower,
    `CapillaryBS.Oblique.short_arc_integral]),
  (`CapillaryBS.Linear.round_identity,
   [`CapillaryBS.Linear.laplace_eq,
    `CapillaryBS.Linear.scaledHessian_eq]),
  (`CapillaryBS.Dual.inverse_smooth,
   [`CapillaryBS.Dual.injOn_DV_strict,
    `CapillaryBS.Dual.hessian_pos,
    `CapillaryBS.Dual.Angles.onto])]

run_cmd do
  let env ← getEnv
  for (result, required) in routes do
    let some thm := env.find? result | throwError "Missing result {result}"
    unless thm.isTheorem do throwError "Expected theorem {result}"
    let used := proofTerms env result
    for step in required do
      unless used.contains step do logError m!"{result} does not use {step}"
    logInfo m!"Checked {required.length} dependencies of {result}."

#check CapillaryBS.theorem_1_1_general
#check CapillaryBS.theorem_1_1
#check CapillaryBS.theorem_1_2
#print axioms CapillaryBS.theorem_1_1
#print axioms CapillaryBS.theorem_1_2
#print axioms CapillaryBS.corollary_2_5
#print axioms CapillaryBS.example_1
#print axioms CapillaryBS.example_2
