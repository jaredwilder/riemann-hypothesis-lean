import Mathlib

set_option autoImplicit false

theorem msl_rh_matching_needs_admissible_root_153 (U : Type) (adm : U → Prop) (match_ : U → Prop) (hunique : ∀ x y : U, match_ x → match_ y → x = y) (w : U) (hw : match_ w) (hbad : ¬ adm w) : ¬ ∃ x : U, match_ x ∧ adm x := by
  rintro ⟨x, hx, hax⟩
  exact hbad ((hunique x w hx hw) ▸ hax)
