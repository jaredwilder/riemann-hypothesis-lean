import Mathlib

set_option autoImplicit false

theorem msl_rh_uninformative_test_091 (Obj Approx : Type) (app : Obj -> Approx) (T : Approx -> Prop) (P : Obj -> Prop) (hconst : ∀ a : Approx, ¬ T a) : (∀ o : Obj, ¬ T (app o)) ∧ ¬ (∃ o1 o2 : Obj, P o1 ∧ ¬ P o2 ∧ (T (app o1) ↔ ¬ T (app o2))) := by
  refine ⟨fun o => hconst (app o), ?_⟩
  rintro ⟨o1, o2, _, _, hiff⟩
  exact (hconst (app o1)) (hiff.mpr (hconst (app o2)))
