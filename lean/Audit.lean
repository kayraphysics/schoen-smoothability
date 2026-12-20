import SchoenSmoothability

/-! Prints the axioms used by every theorem of the project.
Expected: only `propext`, `Classical.choice` and `Quot.sound` (or fewer). -/

open SchoenSmoothability

-- unconditional
#print axioms normal_form
#print axioms change_of_chart
#print axioms polar_part
#print axioms difference_eq
#print axioms difference_add
#print axioms difference_mul
#print axioms difference_param_mul
#print axioms difference_cocycle
#print axioms cube_not_mem
#print axioms cube_not_mem_fermat
#print axioms extends_of_comp_eq_zero
#print axioms comp_eq_zero_of_extends
#print axioms exists_comp_ne_zero
#print axioms connecting_eq_zero_of_lift
#print axioms connecting_ne_zero_of_map
#print axioms exists_retraction
#print axioms hom_eq_zero_of_ext
-- conditional on the fields of the input structures in `Main.lean`
#print axioms SurfaceInputs.forms_lift
#print axioms DeformationInputs.lift_of_tau
#print axioms DeformationInputs.forms_lift_of_not_locally_trivial
#print axioms DeformationInputs.locally_trivial_of_abelian
#print axioms DeformationInputs.splits_of_not_locally_trivial
#print axioms DeformationInputs.locally_trivial_of_K3
