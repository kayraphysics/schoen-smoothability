import SchoenSmoothability

/-! Prints the axioms used by every theorem of the project.
Expected: only `propext`, `Classical.choice` and `Quot.sound` (or fewer). -/

open SchoenSmoothability

-- unconditional
#print axioms normal_form
#print axioms change_of_chart
#print axioms polar_part
#print axioms leibniz_of_sub
#print axioms extends_of_comp_eq_zero
#print axioms comp_eq_zero_of_extends
#print axioms exists_comp_ne_zero
#print axioms connecting_eq_zero_of_lift
#print axioms connecting_ne_zero_of_map
-- conditional on the fields of `SurfaceInputs` and `DeformationInputs`
#print axioms SurfaceInputs.forms_lift
#print axioms DeformationInputs.forms_lift_of_not_locally_trivial
#print axioms DeformationInputs.locally_trivial_of_abelian
