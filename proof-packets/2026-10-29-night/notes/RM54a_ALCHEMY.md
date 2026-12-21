# RM54a ALCHEMY
## ALCHEMY round 1/10
- SHOT RM54a_rh_master.lean : composes RM14b, RM14d, RM15b, RM43, RM41(+RM40), RM15, RM14c. Claims: (psi-up ∨ psi-low ∨ theta ∨ (Nicolas-all ∧ transfer) ∨ (Robin ∧ Osc c>=20 on ¬RH)) → RH; ¬RH → two-sided oscillation; Ingham below 1/2. Verdict: PENDING
- SHOT RM54a_rh_master.lean verdict: CLEAN (rc 0), 'RMA_rh_master' depends on axioms: [propext, Classical.choice, Quot.sound]
## ALCHEMY round 2/10
- SHOT RM54a_mertens_two_constant.lean : composes RM47_mertens2_constant_exists, RM47_key, RM29_mertens_second_sharp. Claims: exists M, RM47u -> M, |RM47u m - M| <= K/log(m+2), explicit interval for M. Verdict: PENDING
- SHOT RM54a_mertens_two_constant.lean verdict: CLEAN (rc 0), axioms [propext, Classical.choice, Quot.sound]
## ALCHEMY round 3/10
- SHOT RM54a_rh_whole_shot.lean : RMA_rh_master Nicolas route, unconditional RH attempt. Verdict: PENDING
- SHOT RM54a_rh_whole_shot.lean verdict: ERRORS. first_error: line 6108 'not a positivity goal' (Nicolas inequality e^gamma log theta(x) < prod p/(p-1) for all x>=3 is the open Nicolas-all piece); line 6109 tauto fails at hnot : ¬RH ⊢ ¬¬RH (transfer = Nicolas' theorem, unformalized). NEXT: formalize Nicolas transfer (¬RH -> some x>=3 with Nicolas failing) - the one route whose other half is a finite-range + asymptotic check.
## ALCHEMY round 4/10 (coordinator order, RM57a)
- SHOT RM57a_rh_nicolas_mertens_master.lean : RM43 + RM55c_transfer_of_excessLink + RM55c_excessLink_of_mertensSign. Claims: (∀x≥3 NicolasHolds) → MertensExcessSign → RH. Verdict: PENDING
- SHOT RM57a_prime_recip_abel.lean : Mathlib sum_mul_eq_sub_sub_integral_mul with theta weights, f=1/(t log t) (RM17 pattern). Claims exact Abel identity for sum_{2<p<=b} 1/p. Verdict: PENDING
- STATUS 18:5x: both RM57a shots still PENDING. Kernel lane 8771 is not answering ('LANE 8771 no answer - waiting'); the attack keeps waiting with patience. Round 4 item (3) (shrinking MertensExcessSign) not yet forged.
