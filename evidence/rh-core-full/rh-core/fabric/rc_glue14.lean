import Mathlib

theorem rc_glue_14
    (H0 : ∀ s : ℂ, 1/2 ≤ s.re → s.re ≤ 1 → (0) ≤ s.im → s.im ≤ (1/2) → s ≠ 1 → riemannZeta s ≠ 0)
    (H1 : ∀ s : ℂ, 1/2 ≤ s.re → s.re ≤ 1 → (1/2) ≤ s.im → s.im ≤ (1) → s ≠ 1 → riemannZeta s ≠ 0)
    (H2 : ∀ s : ℂ, 1/2 ≤ s.re → s.re ≤ 1 → (1) ≤ s.im → s.im ≤ (3/2) → s ≠ 1 → riemannZeta s ≠ 0)
    (H3 : ∀ s : ℂ, 1/2 ≤ s.re → s.re ≤ 1 → (3/2) ≤ s.im → s.im ≤ (2) → s ≠ 1 → riemannZeta s ≠ 0)
    (H4 : ∀ s : ℂ, 1/2 ≤ s.re → s.re ≤ 1 → (2) ≤ s.im → s.im ≤ (5/2) → s ≠ 1 → riemannZeta s ≠ 0)
    (H5 : ∀ s : ℂ, 1/2 ≤ s.re → s.re ≤ 1 → (5/2) ≤ s.im → s.im ≤ (3) → s ≠ 1 → riemannZeta s ≠ 0)
    (H6 : ∀ s : ℂ, 1/2 ≤ s.re → s.re ≤ 1 → (3) ≤ s.im → s.im ≤ (7/2) → s ≠ 1 → riemannZeta s ≠ 0)
    (H7 : ∀ s : ℂ, 1/2 ≤ s.re → s.re ≤ 1 → (7/2) ≤ s.im → s.im ≤ (4) → s ≠ 1 → riemannZeta s ≠ 0)
    (H8 : ∀ s : ℂ, 1/2 ≤ s.re → s.re ≤ 1 → (4) ≤ s.im → s.im ≤ (9/2) → s ≠ 1 → riemannZeta s ≠ 0)
    (H9 : ∀ s : ℂ, 1/2 ≤ s.re → s.re ≤ 1 → (9/2) ≤ s.im → s.im ≤ (5) → s ≠ 1 → riemannZeta s ≠ 0)
    (H10 : ∀ s : ℂ, 1/2 ≤ s.re → s.re ≤ 1 → (5) ≤ s.im → s.im ≤ (11/2) → s ≠ 1 → riemannZeta s ≠ 0)
    (H11 : ∀ s : ℂ, 1/2 ≤ s.re → s.re ≤ 1 → (11/2) ≤ s.im → s.im ≤ (6) → s ≠ 1 → riemannZeta s ≠ 0)
    (H12 : ∀ s : ℂ, 1/2 ≤ s.re → s.re ≤ 1 → (6) ≤ s.im → s.im ≤ (13/2) → s ≠ 1 → riemannZeta s ≠ 0)
    (H13 : ∀ s : ℂ, 1/2 ≤ s.re → s.re ≤ 1 → (13/2) ≤ s.im → s.im ≤ (7) → s ≠ 1 → riemannZeta s ≠ 0)
    (H14 : ∀ s : ℂ, 1/2 ≤ s.re → s.re ≤ 1 → (7) ≤ s.im → s.im ≤ (15/2) → s ≠ 1 → riemannZeta s ≠ 0)
    (H15 : ∀ s : ℂ, 1/2 ≤ s.re → s.re ≤ 1 → (15/2) ≤ s.im → s.im ≤ (8) → s ≠ 1 → riemannZeta s ≠ 0)
    (H16 : ∀ s : ℂ, 1/2 ≤ s.re → s.re ≤ 1 → (8) ≤ s.im → s.im ≤ (17/2) → s ≠ 1 → riemannZeta s ≠ 0)
    (H17 : ∀ s : ℂ, 1/2 ≤ s.re → s.re ≤ 1 → (17/2) ≤ s.im → s.im ≤ (9) → s ≠ 1 → riemannZeta s ≠ 0)
    (H18 : ∀ s : ℂ, 1/2 ≤ s.re → s.re ≤ 1 → (9) ≤ s.im → s.im ≤ (19/2) → s ≠ 1 → riemannZeta s ≠ 0)
    (H19 : ∀ s : ℂ, 1/2 ≤ s.re → s.re ≤ 1 → (19/2) ≤ s.im → s.im ≤ (10) → s ≠ 1 → riemannZeta s ≠ 0)
    (H20 : ∀ s : ℂ, 1/2 ≤ s.re → s.re ≤ 1 → (10) ≤ s.im → s.im ≤ (21/2) → s ≠ 1 → riemannZeta s ≠ 0)
    (H21 : ∀ s : ℂ, 1/2 ≤ s.re → s.re ≤ 1 → (21/2) ≤ s.im → s.im ≤ (11) → s ≠ 1 → riemannZeta s ≠ 0)
    (H22 : ∀ s : ℂ, 1/2 ≤ s.re → s.re ≤ 1 → (11) ≤ s.im → s.im ≤ (23/2) → s ≠ 1 → riemannZeta s ≠ 0)
    (H23 : ∀ s : ℂ, 1/2 ≤ s.re → s.re ≤ 1 → (23/2) ≤ s.im → s.im ≤ (12) → s ≠ 1 → riemannZeta s ≠ 0)
    (H24 : ∀ s : ℂ, 1/2 ≤ s.re → s.re ≤ 1 → (12) ≤ s.im → s.im ≤ (25/2) → s ≠ 1 → riemannZeta s ≠ 0)
    (H25 : ∀ s : ℂ, 1/2 ≤ s.re → s.re ≤ 1 → (25/2) ≤ s.im → s.im ≤ (13) → s ≠ 1 → riemannZeta s ≠ 0)
    (H26 : ∀ s : ℂ, 1/2 ≤ s.re → s.re ≤ 1 → (13) ≤ s.im → s.im ≤ (131/10) → s ≠ 1 → riemannZeta s ≠ 0)
    (H27 : ∀ s : ℂ, 1/2 ≤ s.re → s.re ≤ 1 → (131/10) ≤ s.im → s.im ≤ (66/5) → s ≠ 1 → riemannZeta s ≠ 0)
    (H28 : ∀ s : ℂ, 1/2 ≤ s.re → s.re ≤ 1 → (66/5) ≤ s.im → s.im ≤ (133/10) → s ≠ 1 → riemannZeta s ≠ 0)
    (H29 : ∀ s : ℂ, 1/2 ≤ s.re → s.re ≤ 1 → (133/10) ≤ s.im → s.im ≤ (67/5) → s ≠ 1 → riemannZeta s ≠ 0)
    (H30 : ∀ s : ℂ, 1/2 ≤ s.re → s.re ≤ 1 → (67/5) ≤ s.im → s.im ≤ (27/2) → s ≠ 1 → riemannZeta s ≠ 0)
    (H31 : ∀ s : ℂ, 1/2 ≤ s.re → s.re ≤ 1 → (27/2) ≤ s.im → s.im ≤ (68/5) → s ≠ 1 → riemannZeta s ≠ 0)
    (H32 : ∀ s : ℂ, 1/2 ≤ s.re → s.re ≤ 1 → (68/5) ≤ s.im → s.im ≤ (137/10) → s ≠ 1 → riemannZeta s ≠ 0)
    (H33 : ∀ s : ℂ, 1/2 ≤ s.re → s.re ≤ 1 → (137/10) ≤ s.im → s.im ≤ (69/5) → s ≠ 1 → riemannZeta s ≠ 0)
    (H34 : ∀ s : ℂ, 1/2 ≤ s.re → s.re ≤ 1 → (69/5) ≤ s.im → s.im ≤ (139/10) → s ≠ 1 → riemannZeta s ≠ 0)
    (H35 : ∀ s : ℂ, 1/2 ≤ s.re → s.re ≤ 1 → (139/10) ≤ s.im → s.im ≤ (14) → s ≠ 1 → riemannZeta s ≠ 0)
    : ∀ s : ℂ, 1/2 < s.re → s.re < 1 → 0 < s.im → s.im ≤ 14 → riemannZeta s ≠ 0 := by
  intro s h1 h2 h3 h4
  have hs1 : s ≠ 1 := by rintro rfl; simp at h2
  rcases le_total s.im (1/2) with hb0 | hb0
  · exact H0 s h1.le h2.le (by linarith) hb0 hs1
  · 
    rcases le_total s.im (1) with hb1 | hb1
    · exact H1 s h1.le h2.le (by linarith) hb1 hs1
    · 
      rcases le_total s.im (3/2) with hb2 | hb2
      · exact H2 s h1.le h2.le (by linarith) hb2 hs1
      · 
        rcases le_total s.im (2) with hb3 | hb3
        · exact H3 s h1.le h2.le (by linarith) hb3 hs1
        · 
          rcases le_total s.im (5/2) with hb4 | hb4
          · exact H4 s h1.le h2.le (by linarith) hb4 hs1
          · 
            rcases le_total s.im (3) with hb5 | hb5
            · exact H5 s h1.le h2.le (by linarith) hb5 hs1
            · 
              rcases le_total s.im (7/2) with hb6 | hb6
              · exact H6 s h1.le h2.le (by linarith) hb6 hs1
              · 
                rcases le_total s.im (4) with hb7 | hb7
                · exact H7 s h1.le h2.le (by linarith) hb7 hs1
                · 
                  rcases le_total s.im (9/2) with hb8 | hb8
                  · exact H8 s h1.le h2.le (by linarith) hb8 hs1
                  · 
                    rcases le_total s.im (5) with hb9 | hb9
                    · exact H9 s h1.le h2.le (by linarith) hb9 hs1
                    · 
                      rcases le_total s.im (11/2) with hb10 | hb10
                      · exact H10 s h1.le h2.le (by linarith) hb10 hs1
                      · 
                        rcases le_total s.im (6) with hb11 | hb11
                        · exact H11 s h1.le h2.le (by linarith) hb11 hs1
                        · 
                          rcases le_total s.im (13/2) with hb12 | hb12
                          · exact H12 s h1.le h2.le (by linarith) hb12 hs1
                          · 
                            rcases le_total s.im (7) with hb13 | hb13
                            · exact H13 s h1.le h2.le (by linarith) hb13 hs1
                            · 
                              rcases le_total s.im (15/2) with hb14 | hb14
                              · exact H14 s h1.le h2.le (by linarith) hb14 hs1
                              · 
                                rcases le_total s.im (8) with hb15 | hb15
                                · exact H15 s h1.le h2.le (by linarith) hb15 hs1
                                · 
                                  rcases le_total s.im (17/2) with hb16 | hb16
                                  · exact H16 s h1.le h2.le (by linarith) hb16 hs1
                                  · 
                                    rcases le_total s.im (9) with hb17 | hb17
                                    · exact H17 s h1.le h2.le (by linarith) hb17 hs1
                                    · 
                                      rcases le_total s.im (19/2) with hb18 | hb18
                                      · exact H18 s h1.le h2.le (by linarith) hb18 hs1
                                      · 
                                        rcases le_total s.im (10) with hb19 | hb19
                                        · exact H19 s h1.le h2.le (by linarith) hb19 hs1
                                        · 
                                          rcases le_total s.im (21/2) with hb20 | hb20
                                          · exact H20 s h1.le h2.le (by linarith) hb20 hs1
                                          · 
                                            rcases le_total s.im (11) with hb21 | hb21
                                            · exact H21 s h1.le h2.le (by linarith) hb21 hs1
                                            · 
                                              rcases le_total s.im (23/2) with hb22 | hb22
                                              · exact H22 s h1.le h2.le (by linarith) hb22 hs1
                                              · 
                                                rcases le_total s.im (12) with hb23 | hb23
                                                · exact H23 s h1.le h2.le (by linarith) hb23 hs1
                                                · 
                                                  rcases le_total s.im (25/2) with hb24 | hb24
                                                  · exact H24 s h1.le h2.le (by linarith) hb24 hs1
                                                  · 
                                                    rcases le_total s.im (13) with hb25 | hb25
                                                    · exact H25 s h1.le h2.le (by linarith) hb25 hs1
                                                    · 
                                                      rcases le_total s.im (131/10) with hb26 | hb26
                                                      · exact H26 s h1.le h2.le (by linarith) hb26 hs1
                                                      · 
                                                        rcases le_total s.im (66/5) with hb27 | hb27
                                                        · exact H27 s h1.le h2.le (by linarith) hb27 hs1
                                                        · 
                                                          rcases le_total s.im (133/10) with hb28 | hb28
                                                          · exact H28 s h1.le h2.le (by linarith) hb28 hs1
                                                          · 
                                                            rcases le_total s.im (67/5) with hb29 | hb29
                                                            · exact H29 s h1.le h2.le (by linarith) hb29 hs1
                                                            · 
                                                              rcases le_total s.im (27/2) with hb30 | hb30
                                                              · exact H30 s h1.le h2.le (by linarith) hb30 hs1
                                                              · 
                                                                rcases le_total s.im (68/5) with hb31 | hb31
                                                                · exact H31 s h1.le h2.le (by linarith) hb31 hs1
                                                                · 
                                                                  rcases le_total s.im (137/10) with hb32 | hb32
                                                                  · exact H32 s h1.le h2.le (by linarith) hb32 hs1
                                                                  · 
                                                                    rcases le_total s.im (69/5) with hb33 | hb33
                                                                    · exact H33 s h1.le h2.le (by linarith) hb33 hs1
                                                                    · 
                                                                      rcases le_total s.im (139/10) with hb34 | hb34
                                                                      · exact H34 s h1.le h2.le (by linarith) hb34 hs1
                                                                      · 
                                                                        exact H35 s h1.le h2.le (by linarith) (by norm_num; linarith) hs1

#print axioms rc_glue_14
