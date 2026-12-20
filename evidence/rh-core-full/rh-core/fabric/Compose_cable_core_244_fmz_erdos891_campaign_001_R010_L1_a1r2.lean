import Mathlib

set_option maxHeartbeats 400000

theorem bank_0  : 999997304513 < 1000000 * 1000000 := by
  decide +kernel

theorem bank_1 (k : Nat) (hk : 1 <= k) : k * ((2*k+1) * (2*k+2)) = (k+1) * ((2*k) * (2*k-1)) + 4*k*(k+1) := by
  first
    | ((decide +kernel) <;> done)
    | ((with_unfolding_all decide) <;> done)
    | ((intros; decide +kernel) <;> done)
    | ((omega) <;> done)
    | ((rfl) <;> done)
    | ((simp) <;> done)
    | ((trivial) <;> done)
    | ((simp_all) <;> done)
    | ((grind) <;> done)
    | ((intros; omega) <;> done)
    | ((intros; simp_all) <;> done)
    | ((constructor <;> omega) <;> done)
    | ((constructor <;> simp_all) <;> done)
    | ((decide) <;> done)
    | ((simp [SqLib_rh_link_three_bracket_038_and0_0.sq_rh_link_three_bracket_038, SqLib_rh_link_three_bracket_038_and0_1.sq_rh_link_three_bracket_038_and0, SqLib_rh_link_three_bracket_038_and0_2.sq_erdos681_exempt_family_core, SqLib_rh_link_three_bracket_038_and0_3.sq_rh_link_three_bracket_038_and1, SqLib_rh_link_three_bracket_038_and0_4.sq_fmz_erdos1085_campaign_001_R005_L1, SqLib_rh_link_three_bracket_038_and0_5.sq_fmz_erdos197_campaign_001_R004_L1, SqLib_rh_link_three_bracket_038_and0_6.sq_fmz_erdos197_campaign_001_R004_L1_a3r1, SqLib_rh_link_three_bracket_038_and0_7.sq_fmz_erdos197_campaign_001_R004_L1_a3r2]) <;> done)
    | ((simp_all [SqLib_rh_link_three_bracket_038_and0_0.sq_rh_link_three_bracket_038, SqLib_rh_link_three_bracket_038_and0_1.sq_rh_link_three_bracket_038_and0, SqLib_rh_link_three_bracket_038_and0_2.sq_erdos681_exempt_family_core, SqLib_rh_link_three_bracket_038_and0_3.sq_rh_link_three_bracket_038_and1, SqLib_rh_link_three_bracket_038_and0_4.sq_fmz_erdos1085_campaign_001_R005_L1, SqLib_rh_link_three_bracket_038_and0_5.sq_fmz_erdos197_campaign_001_R004_L1, SqLib_rh_link_three_bracket_038_and0_6.sq_fmz_erdos197_campaign_001_R004_L1_a3r1, SqLib_rh_link_three_bracket_038_and0_7.sq_fmz_erdos197_campaign_001_R004_L1_a3r2]) <;> done)
    | ((intros; simp_all [SqLib_rh_link_three_bracket_038_and0_0.sq_rh_link_three_bracket_038, SqLib_rh_link_three_bracket_038_and0_1.sq_rh_link_three_bracket_038_and0, SqLib_rh_link_three_bracket_038_and0_2.sq_erdos681_exempt_family_core, SqLib_rh_link_three_bracket_038_and0_3.sq_rh_link_three_bracket_038_and1, SqLib_rh_link_three_bracket_038_and0_4.sq_fmz_erdos1085_campaign_001_R005_L1, SqLib_rh_link_three_bracket_038_and0_5.sq_fmz_erdos197_campaign_001_R004_L1, SqLib_rh_link_three_bracket_038_and0_6.sq_fmz_erdos197_campaign_001_R004_L1_a3r1, SqLib_rh_link_three_bracket_038_and0_7.sq_fmz_erdos197_campaign_001_R004_L1_a3r2]) <;> done)
    | ((grind [SqLib_rh_link_three_bracket_038_and0_0.sq_rh_link_three_bracket_038, SqLib_rh_link_three_bracket_038_and0_1.sq_rh_link_three_bracket_038_and0, SqLib_rh_link_three_bracket_038_and0_2.sq_erdos681_exempt_family_core, SqLib_rh_link_three_bracket_038_and0_3.sq_rh_link_three_bracket_038_and1, SqLib_rh_link_three_bracket_038_and0_4.sq_fmz_erdos1085_campaign_001_R005_L1, SqLib_rh_link_three_bracket_038_and0_5.sq_fmz_erdos197_campaign_001_R004_L1, SqLib_rh_link_three_bracket_038_and0_6.sq_fmz_erdos197_campaign_001_R004_L1_a3r1, SqLib_rh_link_three_bracket_038_and0_7.sq_fmz_erdos197_campaign_001_R004_L1_a3r2]) <;> done)
    | ((exact SqLib_rh_link_three_bracket_038_and0_0.sq_rh_link_three_bracket_038) <;> done)
    | ((intros; exact SqLib_rh_link_three_bracket_038_and0_0.sq_rh_link_three_bracket_038 _ ‹_›) <;> done)
    | ((intros; exact SqLib_rh_link_three_bracket_038_and0_0.sq_rh_link_three_bracket_038 _) <;> done)
    | ((apply SqLib_rh_link_three_bracket_038_and0_0.sq_rh_link_three_bracket_038 <;> omega) <;> done)
    | ((intros; apply SqLib_rh_link_three_bracket_038_and0_0.sq_rh_link_three_bracket_038 <;> first | omega | simp_all) <;> done)
    | ((intros; first | exact SqLib_rh_link_three_bracket_038_and0_0.sq_rh_link_three_bracket_038 _ | omega) <;> done)
    | ((exact SqLib_rh_link_three_bracket_038_and0_1.sq_rh_link_three_bracket_038_and0) <;> done)
    | ((intros; exact SqLib_rh_link_three_bracket_038_and0_1.sq_rh_link_three_bracket_038_and0 _ ‹_›) <;> done)
    | ((intros; exact SqLib_rh_link_three_bracket_038_and0_1.sq_rh_link_three_bracket_038_and0 _) <;> done)
    | ((apply SqLib_rh_link_three_bracket_038_and0_1.sq_rh_link_three_bracket_038_and0 <;> omega) <;> done)
    | ((intros; apply SqLib_rh_link_three_bracket_038_and0_1.sq_rh_link_three_bracket_038_and0 <;> first | omega | simp_all) <;> done)
    | ((intros; first | exact SqLib_rh_link_three_bracket_038_and0_1.sq_rh_link_three_bracket_038_and0 _ | omega) <;> done)
    | ((exact SqLib_rh_link_three_bracket_038_and0_2.sq_erdos681_exempt_family_core) <;> done)
    | ((intros; exact SqLib_rh_link_three_bracket_038_and0_2.sq_erdos681_exempt_family_core _ ‹_›) <;> done)
    | ((intros; exact SqLib_rh_link_three_bracket_038_and0_2.sq_erdos681_exempt_family_core _) <;> done)
    | ((apply SqLib_rh_link_three_bracket_038_and0_2.sq_erdos681_exempt_family_core <;> omega) <;> done)
    | ((intros; apply SqLib_rh_link_three_bracket_038_and0_2.sq_erdos681_exempt_family_core <;> first | omega | simp_all) <;> done)
    | ((intros; first | exact SqLib_rh_link_three_bracket_038_and0_2.sq_erdos681_exempt_family_core _ | omega) <;> done)
    | ((exact SqLib_rh_link_three_bracket_038_and0_3.sq_rh_link_three_bracket_038_and1) <;> done)
    | ((intros; exact SqLib_rh_link_three_bracket_038_and0_3.sq_rh_link_three_bracket_038_and1 _ ‹_›) <;> done)
    | ((intros; exact SqLib_rh_link_three_bracket_038_and0_3.sq_rh_link_three_bracket_038_and1 _) <;> done)
    | ((apply SqLib_rh_link_three_bracket_038_and0_3.sq_rh_link_three_bracket_038_and1 <;> omega) <;> done)
    | ((intros; apply SqLib_rh_link_three_bracket_038_and0_3.sq_rh_link_three_bracket_038_and1 <;> first | omega | simp_all) <;> done)
    | ((intros; first | exact SqLib_rh_link_three_bracket_038_and0_3.sq_rh_link_three_bracket_038_and1 _ | omega) <;> done)
    | ((exact SqLib_rh_link_three_bracket_038_and0_4.sq_fmz_erdos1085_campaign_001_R005_L1) <;> done)
    | ((intros; exact SqLib_rh_link_three_bracket_038_and0_4.sq_fmz_erdos1085_campaign_001_R005_L1 _ ‹_›) <;> done)
    | ((intros; exact SqLib_rh_link_three_bracket_038_and0_4.sq_fmz_erdos1085_campaign_001_R005_L1 _) <;> done)
    | ((apply SqLib_rh_link_three_bracket_038_and0_4.sq_fmz_erdos1085_campaign_001_R005_L1 <;> omega) <;> done)
    | ((intros; apply SqLib_rh_link_three_bracket_038_and0_4.sq_fmz_erdos1085_campaign_001_R005_L1 <;> first | omega | simp_all) <;> done)
    | ((intros; first | exact SqLib_rh_link_three_bracket_038_and0_4.sq_fmz_erdos1085_campaign_001_R005_L1 _ | omega) <;> done)
    | ((exact SqLib_rh_link_three_bracket_038_and0_5.sq_fmz_erdos197_campaign_001_R004_L1) <;> done)
    | ((intros; exact SqLib_rh_link_three_bracket_038_and0_5.sq_fmz_erdos197_campaign_001_R004_L1 _ ‹_›) <;> done)
    | ((intros; exact SqLib_rh_link_three_bracket_038_and0_5.sq_fmz_erdos197_campaign_001_R004_L1 _) <;> done)
    | ((apply SqLib_rh_link_three_bracket_038_and0_5.sq_fmz_erdos197_campaign_001_R004_L1 <;> omega) <;> done)
    | ((intros; apply SqLib_rh_link_three_bracket_038_and0_5.sq_fmz_erdos197_campaign_001_R004_L1 <;> first | omega | simp_all) <;> done)
    | ((intros; first | exact SqLib_rh_link_three_bracket_038_and0_5.sq_fmz_erdos197_campaign_001_R004_L1 _ | omega) <;> done)
    | ((exact SqLib_rh_link_three_bracket_038_and0_6.sq_fmz_erdos197_campaign_001_R004_L1_a3r1) <;> done)
    | ((intros; exact SqLib_rh_link_three_bracket_038_and0_6.sq_fmz_erdos197_campaign_001_R004_L1_a3r1 _ ‹_›) <;> done)
    | ((intros; exact SqLib_rh_link_three_bracket_038_and0_6.sq_fmz_erdos197_campaign_001_R004_L1_a3r1 _) <;> done)
    | ((apply SqLib_rh_link_three_bracket_038_and0_6.sq_fmz_erdos197_campaign_001_R004_L1_a3r1 <;> omega) <;> done)
    | ((intros; apply SqLib_rh_link_three_bracket_038_and0_6.sq_fmz_erdos197_campaign_001_R004_L1_a3r1 <;> first | omega | simp_all) <;> done)
    | ((intros; first | exact SqLib_rh_link_three_bracket_038_and0_6.sq_fmz_erdos197_campaign_001_R004_L1_a3r1 _ | omega) <;> done)
    | ((exact SqLib_rh_link_three_bracket_038_and0_7.sq_fmz_erdos197_campaign_001_R004_L1_a3r2) <;> done)
    | ((intros; exact SqLib_rh_link_three_bracket_038_and0_7.sq_fmz_erdos197_campaign_001_R004_L1_a3r2 _ ‹_›) <;> done)
    | ((intros; exact SqLib_rh_link_three_bracket_038_and0_7.sq_fmz_erdos197_campaign_001_R004_L1_a3r2 _) <;> done)
    | ((apply SqLib_rh_link_three_bracket_038_and0_7.sq_fmz_erdos197_campaign_001_R004_L1_a3r2 <;> omega) <;> done)
    | ((intros; apply SqLib_rh_link_three_bracket_038_and0_7.sq_fmz_erdos197_campaign_001_R004_L1_a3r2 <;> first | omega | simp_all) <;> done)
    | ((intros; first | exact SqLib_rh_link_three_bracket_038_and0_7.sq_fmz_erdos197_campaign_001_R004_L1_a3r2 _ | omega) <;> done)

theorem bank_2 (k : Nat) (hk : 1 <= k) : (True -> True) := by
  decide +kernel

theorem bank_3 (m : Nat) (hm : 1 <= m) : (m - 1) * (m + 2) < m * (m + 1) := by
  first
    | ((decide +kernel) <;> done)
    | ((with_unfolding_all decide) <;> done)
    | ((intros; decide +kernel) <;> done)
    | ((omega) <;> done)
    | ((rfl) <;> done)
    | ((simp) <;> done)
    | ((trivial) <;> done)
    | ((simp_all) <;> done)
    | ((grind) <;> done)
    | ((intros; omega) <;> done)
    | ((intros; simp_all) <;> done)
    | ((constructor <;> omega) <;> done)
    | ((constructor <;> simp_all) <;> done)
    | ((decide) <;> done)
    | ((simp [SqLib_rh_sharpness_strict_and_monotone_019_and0_0.sq_r55_es_recurrence_thm_v2, SqLib_rh_sharpness_strict_and_monotone_019_and0_1.sq_rh_link_three_bracket_038_and0, SqLib_rh_sharpness_strict_and_monotone_019_and0_2.sq_rh_sharpness_strict_and_monotone_019, SqLib_rh_sharpness_strict_and_monotone_019_and0_3.sq_rh_sharpness_strict_and_monotone_019_and0, SqLib_rh_sharpness_strict_and_monotone_019_and0_4.sq_rh_sharpness_strict_and_monotone_019_and1, SqLib_rh_sharpness_strict_and_monotone_019_and0_5.sq_erdos681_trialdiv_999997304513_2_100000, SqLib_rh_sharpness_strict_and_monotone_019_and0_6.sq_fmz_erdos1085_campaign_001_R005_L1, SqLib_rh_sharpness_strict_and_monotone_019_and0_7.sq_fmz_erdos11_campaign_001_R012_LIVE_CASES_COVERED_3_200_a1r2]) <;> done)
    | ((simp_all [SqLib_rh_sharpness_strict_and_monotone_019_and0_0.sq_r55_es_recurrence_thm_v2, SqLib_rh_sharpness_strict_and_monotone_019_and0_1.sq_rh_link_three_bracket_038_and0, SqLib_rh_sharpness_strict_and_monotone_019_and0_2.sq_rh_sharpness_strict_and_monotone_019, SqLib_rh_sharpness_strict_and_monotone_019_and0_3.sq_rh_sharpness_strict_and_monotone_019_and0, SqLib_rh_sharpness_strict_and_monotone_019_and0_4.sq_rh_sharpness_strict_and_monotone_019_and1, SqLib_rh_sharpness_strict_and_monotone_019_and0_5.sq_erdos681_trialdiv_999997304513_2_100000, SqLib_rh_sharpness_strict_and_monotone_019_and0_6.sq_fmz_erdos1085_campaign_001_R005_L1, SqLib_rh_sharpness_strict_and_monotone_019_and0_7.sq_fmz_erdos11_campaign_001_R012_LIVE_CASES_COVERED_3_200_a1r2]) <;> done)
    | ((intros; simp_all [SqLib_rh_sharpness_strict_and_monotone_019_and0_0.sq_r55_es_recurrence_thm_v2, SqLib_rh_sharpness_strict_and_monotone_019_and0_1.sq_rh_link_three_bracket_038_and0, SqLib_rh_sharpness_strict_and_monotone_019_and0_2.sq_rh_sharpness_strict_and_monotone_019, SqLib_rh_sharpness_strict_and_monotone_019_and0_3.sq_rh_sharpness_strict_and_monotone_019_and0, SqLib_rh_sharpness_strict_and_monotone_019_and0_4.sq_rh_sharpness_strict_and_monotone_019_and1, SqLib_rh_sharpness_strict_and_monotone_019_and0_5.sq_erdos681_trialdiv_999997304513_2_100000, SqLib_rh_sharpness_strict_and_monotone_019_and0_6.sq_fmz_erdos1085_campaign_001_R005_L1, SqLib_rh_sharpness_strict_and_monotone_019_and0_7.sq_fmz_erdos11_campaign_001_R012_LIVE_CASES_COVERED_3_200_a1r2]) <;> done)
    | ((grind [SqLib_rh_sharpness_strict_and_monotone_019_and0_0.sq_r55_es_recurrence_thm_v2, SqLib_rh_sharpness_strict_and_monotone_019_and0_1.sq_rh_link_three_bracket_038_and0, SqLib_rh_sharpness_strict_and_monotone_019_and0_2.sq_rh_sharpness_strict_and_monotone_019, SqLib_rh_sharpness_strict_and_monotone_019_and0_3.sq_rh_sharpness_strict_and_monotone_019_and0, SqLib_rh_sharpness_strict_and_monotone_019_and0_4.sq_rh_sharpness_strict_and_monotone_019_and1, SqLib_rh_sharpness_strict_and_monotone_019_and0_5.sq_erdos681_trialdiv_999997304513_2_100000, SqLib_rh_sharpness_strict_and_monotone_019_and0_6.sq_fmz_erdos1085_campaign_001_R005_L1, SqLib_rh_sharpness_strict_and_monotone_019_and0_7.sq_fmz_erdos11_campaign_001_R012_LIVE_CASES_COVERED_3_200_a1r2]) <;> done)
    | ((exact SqLib_rh_sharpness_strict_and_monotone_019_and0_0.sq_r55_es_recurrence_thm_v2) <;> done)
    | ((intros; exact SqLib_rh_sharpness_strict_and_monotone_019_and0_0.sq_r55_es_recurrence_thm_v2 _ ‹_›) <;> done)
    | ((intros; exact SqLib_rh_sharpness_strict_and_monotone_019_and0_0.sq_r55_es_recurrence_thm_v2 _) <;> done)
    | ((apply SqLib_rh_sharpness_strict_and_monotone_019_and0_0.sq_r55_es_recurrence_thm_v2 <;> omega) <;> done)
    | ((intros; apply SqLib_rh_sharpness_strict_and_monotone_019_and0_0.sq_r55_es_recurrence_thm_v2 <;> first | omega | simp_all) <;> done)
    | ((intros; first | exact SqLib_rh_sharpness_strict_and_monotone_019_and0_0.sq_r55_es_recurrence_thm_v2 _ | omega) <;> done)
    | ((exact SqLib_rh_sharpness_strict_and_monotone_019_and0_1.sq_rh_link_three_bracket_038_and0) <;> done)
    | ((intros; exact SqLib_rh_sharpness_strict_and_monotone_019_and0_1.sq_rh_link_three_bracket_038_and0 _ ‹_›) <;> done)
    | ((intros; exact SqLib_rh_sharpness_strict_and_monotone_019_and0_1.sq_rh_link_three_bracket_038_and0 _) <;> done)
    | ((apply SqLib_rh_sharpness_strict_and_monotone_019_and0_1.sq_rh_link_three_bracket_038_and0 <;> omega) <;> done)
    | ((intros; apply SqLib_rh_sharpness_strict_and_monotone_019_and0_1.sq_rh_link_three_bracket_038_and0 <;> first | omega | simp_all) <;> done)
    | ((intros; first | exact SqLib_rh_sharpness_strict_and_monotone_019_and0_1.sq_rh_link_three_bracket_038_and0 _ | omega) <;> done)
    | ((exact SqLib_rh_sharpness_strict_and_monotone_019_and0_2.sq_rh_sharpness_strict_and_monotone_019) <;> done)
    | ((intros; exact SqLib_rh_sharpness_strict_and_monotone_019_and0_2.sq_rh_sharpness_strict_and_monotone_019 _ ‹_›) <;> done)
    | ((intros; exact SqLib_rh_sharpness_strict_and_monotone_019_and0_2.sq_rh_sharpness_strict_and_monotone_019 _) <;> done)
    | ((apply SqLib_rh_sharpness_strict_and_monotone_019_and0_2.sq_rh_sharpness_strict_and_monotone_019 <;> omega) <;> done)
    | ((intros; apply SqLib_rh_sharpness_strict_and_monotone_019_and0_2.sq_rh_sharpness_strict_and_monotone_019 <;> first | omega | simp_all) <;> done)
    | ((intros; first | exact SqLib_rh_sharpness_strict_and_monotone_019_and0_2.sq_rh_sharpness_strict_and_monotone_019 _ | omega) <;> done)
    | ((exact SqLib_rh_sharpness_strict_and_monotone_019_and0_3.sq_rh_sharpness_strict_and_monotone_019_and0) <;> done)
    | ((intros; exact SqLib_rh_sharpness_strict_and_monotone_019_and0_3.sq_rh_sharpness_strict_and_monotone_019_and0 _ ‹_›) <;> done)
    | ((intros; exact SqLib_rh_sharpness_strict_and_monotone_019_and0_3.sq_rh_sharpness_strict_and_monotone_019_and0 _) <;> done)
    | ((apply SqLib_rh_sharpness_strict_and_monotone_019_and0_3.sq_rh_sharpness_strict_and_monotone_019_and0 <;> omega) <;> done)
    | ((intros; apply SqLib_rh_sharpness_strict_and_monotone_019_and0_3.sq_rh_sharpness_strict_and_monotone_019_and0 <;> first | omega | simp_all) <;> done)
    | ((intros; first | exact SqLib_rh_sharpness_strict_and_monotone_019_and0_3.sq_rh_sharpness_strict_and_monotone_019_and0 _ | omega) <;> done)
    | ((exact SqLib_rh_sharpness_strict_and_monotone_019_and0_4.sq_rh_sharpness_strict_and_monotone_019_and1) <;> done)
    | ((intros; exact SqLib_rh_sharpness_strict_and_monotone_019_and0_4.sq_rh_sharpness_strict_and_monotone_019_and1 _ ‹_›) <;> done)
    | ((intros; exact SqLib_rh_sharpness_strict_and_monotone_019_and0_4.sq_rh_sharpness_strict_and_monotone_019_and1 _) <;> done)
    | ((apply SqLib_rh_sharpness_strict_and_monotone_019_and0_4.sq_rh_sharpness_strict_and_monotone_019_and1 <;> omega) <;> done)
    | ((intros; apply SqLib_rh_sharpness_strict_and_monotone_019_and0_4.sq_rh_sharpness_strict_and_monotone_019_and1 <;> first | omega | simp_all) <;> done)
    | ((intros; first | exact SqLib_rh_sharpness_strict_and_monotone_019_and0_4.sq_rh_sharpness_strict_and_monotone_019_and1 _ | omega) <;> done)
    | ((exact SqLib_rh_sharpness_strict_and_monotone_019_and0_5.sq_erdos681_trialdiv_999997304513_2_100000) <;> done)
    | ((intros; exact SqLib_rh_sharpness_strict_and_monotone_019_and0_5.sq_erdos681_trialdiv_999997304513_2_100000 _ ‹_›) <;> done)
    | ((intros; exact SqLib_rh_sharpness_strict_and_monotone_019_and0_5.sq_erdos681_trialdiv_999997304513_2_100000 _) <;> done)
    | ((apply SqLib_rh_sharpness_strict_and_monotone_019_and0_5.sq_erdos681_trialdiv_999997304513_2_100000 <;> omega) <;> done)
    | ((intros; apply SqLib_rh_sharpness_strict_and_monotone_019_and0_5.sq_erdos681_trialdiv_999997304513_2_100000 <;> first | omega | simp_all) <;> done)
    | ((intros; first | exact SqLib_rh_sharpness_strict_and_monotone_019_and0_5.sq_erdos681_trialdiv_999997304513_2_100000 _ | omega) <;> done)
    | ((exact SqLib_rh_sharpness_strict_and_monotone_019_and0_6.sq_fmz_erdos1085_campaign_001_R005_L1) <;> done)
    | ((intros; exact SqLib_rh_sharpness_strict_and_monotone_019_and0_6.sq_fmz_erdos1085_campaign_001_R005_L1 _ ‹_›) <;> done)
    | ((intros; exact SqLib_rh_sharpness_strict_and_monotone_019_and0_6.sq_fmz_erdos1085_campaign_001_R005_L1 _) <;> done)
    | ((apply SqLib_rh_sharpness_strict_and_monotone_019_and0_6.sq_fmz_erdos1085_campaign_001_R005_L1 <;> omega) <;> done)
    | ((intros; apply SqLib_rh_sharpness_strict_and_monotone_019_and0_6.sq_fmz_erdos1085_campaign_001_R005_L1 <;> first | omega | simp_all) <;> done)
    | ((intros; first | exact SqLib_rh_sharpness_strict_and_monotone_019_and0_6.sq_fmz_erdos1085_campaign_001_R005_L1 _ | omega) <;> done)
    | ((exact SqLib_rh_sharpness_strict_and_monotone_019_and0_7.sq_fmz_erdos11_campaign_001_R012_LIVE_CASES_COVERED_3_200_a1r2) <;> done)
    | ((intros; exact SqLib_rh_sharpness_strict_and_monotone_019_and0_7.sq_fmz_erdos11_campaign_001_R012_LIVE_CASES_COVERED_3_200_a1r2 _ ‹_›) <;> done)
    | ((intros; exact SqLib_rh_sharpness_strict_and_monotone_019_and0_7.sq_fmz_erdos11_campaign_001_R012_LIVE_CASES_COVERED_3_200_a1r2 _) <;> done)
    | ((apply SqLib_rh_sharpness_strict_and_monotone_019_and0_7.sq_fmz_erdos11_campaign_001_R012_LIVE_CASES_COVERED_3_200_a1r2 <;> omega) <;> done)
    | ((intros; apply SqLib_rh_sharpness_strict_and_monotone_019_and0_7.sq_fmz_erdos11_campaign_001_R012_LIVE_CASES_COVERED_3_200_a1r2 <;> first | omega | simp_all) <;> done)
    | ((intros; first | exact SqLib_rh_sharpness_strict_and_monotone_019_and0_7.sq_fmz_erdos11_campaign_001_R012_LIVE_CASES_COVERED_3_200_a1r2 _ | omega) <;> done)

theorem bank_4 (m : Nat) (hm : 1 <= m) : (m - 1) * 1 < 1 * (m + 1) := by
  omega

theorem bank_5  : 1068 + 5 = 29 * 37 := by
  decide +kernel

theorem bank_6  : (∀ q, q < 29 → 2 ≤ q → (1068 + 5) % q ≠ 0) := by
  decide +kernel

theorem bank_7  : 5 ^ 2 < 29 := by
  decide +kernel

theorem bank_8  : localOK = true := by
  decide +kernel

theorem bank_9  : ¬ (check = true) := by
  decide +kernel

theorem bank_10  : ¬ (f3 1 = 1) := by
  decide +kernel

theorem bank_11  : ¬ (f3 7 = 3) := by
  decide +kernel

theorem bank_12  : ¬ (f3 3 = 2) := by
  decide +kernel

theorem bank_13  : ¬ (witnessK1 = true) := by
  decide +kernel

theorem bank_14  : ¬ (L1check = true) := by
  decide +kernel

theorem bank_15  : ¬ (lemmaL1check = true) := by
  decide +kernel

theorem bank_16  : ¬ (f3 2 = 2) := by
  decide +kernel

theorem bank_17  : ¬ (f3 5 = 3) := by
  decide +kernel

theorem bank_18  : ¬ (checkL1 = true) := by
  decide +kernel

theorem bank_19  : ¬ (f3 4 = 3) := by
  decide +kernel

theorem bank_20  : ¬ (check_k1 40 = true) := by
  decide +kernel

theorem bank_21  : ¬ (f3 6 = 3) := by
  decide +kernel

theorem bank_22  : ¬ (checkRange 1 1000 = true) := by
  decide +kernel

theorem bank_23  : ¬ (f3 1 = 1 ∧ f3 2 = 2 ∧ f3 3 = 2 ∧ f3 4 = 3 ∧ f3 5 = 3 ∧ f3 6 = 3 ∧ f3 7 = 3) := by
  decide +kernel

theorem bank_24  : ¬ (checkL1 12 12 = true) := by
  decide +kernel

-- total, computable Omega: number of prime factors with multiplicity, by trial division
partial def Omega : Nat -> Nat
  | 0 => 0
  | 1 => 0
  | n =>
      let d := smallestFactor n
      1 + Omega (n / d)
where
  smallestFactor : Nat -> Nat
    | n => go 2 n
  go : Nat -> Nat -> Nat
    | d, n => if d * d > n then n else if n % d == 0 then d else go (d+1) n

def omegaGE3 (n : Nat) : Bool := Omega n >= 3

def checkSmall : Bool :=
  -- within {1..7}: Omega(n) <= 2 exactly for n in {1,2}
  ((List.range 7).map (fun i => i + 1)).all (fun n =>
    (omegaGE3 n) == (n >= 3))
  -- Omega(8) = 3, and 8 in [n, n+6) for n = 3..6
  && omegaGE3 8

def checkCeiling (bound : Nat) : Bool :=
  -- for every 7 <= n <= bound: m = 6*ceil(n/6) satisfies n <= m < n+6 and Omega(m) >= 3
  (List.range (bound - 6)).all (fun d =>
    let n := 7 + d
    let t := (n + 5) / 6
    let m := 6 * t
    n <= m && m < n + 6 && omegaGE3 m)

def checkL1 : Bool := checkSmall && checkCeiling 1000
theorem compose_cable_core_244_fmz_erdos891_campaign_001_R010_L1_a1r2  : checkL1 = true := by
  first
  | (exact bank_0)
  | (simpa using bank_0)
  | (exact bank_0 _)
  | (exact bank_1)
  | (simpa using bank_1)
  | (exact bank_1 _)
  | (exact bank_2)
  | (simpa using bank_2)
  | (exact bank_2 _)
  | (exact bank_3)
  | (simpa using bank_3)
  | (exact bank_3 _)
  | (exact bank_4)
  | (simpa using bank_4)
  | (exact bank_4 _)
  | (exact bank_5)
  | (simpa using bank_5)
  | (exact bank_5 _)
  | (exact bank_6)
  | (simpa using bank_6)
  | (exact bank_6 _)
  | (exact bank_7)
  | (simpa using bank_7)
  | (exact bank_7 _)
  | (exact bank_8)
  | (simpa using bank_8)
  | (exact bank_8 _)
  | (exact bank_9)
  | (simpa using bank_9)
  | (exact bank_9 _)
  | (exact bank_10)
  | (simpa using bank_10)
  | (exact bank_10 _)
  | (exact bank_11)
  | (simpa using bank_11)
  | (exact bank_11 _)
  | (exact bank_12)
  | (simpa using bank_12)
  | (exact bank_12 _)
  | (exact bank_13)
  | (simpa using bank_13)
  | (exact bank_13 _)
  | (exact bank_14)
  | (simpa using bank_14)
  | (exact bank_14 _)
  | (exact bank_15)
  | (simpa using bank_15)
  | (exact bank_15 _)
  | (exact bank_16)
  | (simpa using bank_16)
  | (exact bank_16 _)
  | (exact bank_17)
  | (simpa using bank_17)
  | (exact bank_17 _)
  | (exact bank_18)
  | (simpa using bank_18)
  | (exact bank_18 _)
  | (exact bank_19)
  | (simpa using bank_19)
  | (exact bank_19 _)
  | (exact bank_20)
  | (simpa using bank_20)
  | (exact bank_20 _)
  | (exact bank_21)
  | (simpa using bank_21)
  | (exact bank_21 _)
  | (exact bank_22)
  | (simpa using bank_22)
  | (exact bank_22 _)
  | (exact bank_23)
  | (simpa using bank_23)
  | (exact bank_23 _)
  | (exact bank_24)
  | (simpa using bank_24)
  | (exact bank_24 _)
  | (exact bank_0 ‹_›)
  | (exact (bank_0).mp ‹_›)
  | (exact (bank_0).mpr ‹_›)
  | (exact bank_0 (by assumption))
  | (simpa using bank_0 ‹_›)
  | (exact bank_1 ‹_›)
  | (exact (bank_1).mp ‹_›)
  | (exact (bank_1).mpr ‹_›)
  | (exact bank_1 (by assumption))
  | (simpa using bank_1 ‹_›)
  | (exact bank_2 ‹_›)
  | (exact (bank_2).mp ‹_›)
  | (exact (bank_2).mpr ‹_›)
  | (exact bank_2 (by assumption))
  | (simpa using bank_2 ‹_›)
  | (exact bank_3 ‹_›)
  | (exact (bank_3).mp ‹_›)
  | (exact (bank_3).mpr ‹_›)
  | (exact bank_3 (by assumption))
  | (simpa using bank_3 ‹_›)
  | (exact bank_4 ‹_›)
  | (exact (bank_4).mp ‹_›)
  | (exact (bank_4).mpr ‹_›)
  | (exact bank_4 (by assumption))
  | (simpa using bank_4 ‹_›)
  | (exact bank_5 ‹_›)
  | (exact (bank_5).mp ‹_›)
  | (exact (bank_5).mpr ‹_›)
  | (exact bank_5 (by assumption))
  | (simpa using bank_5 ‹_›)
  | (exact bank_6 ‹_›)
  | (exact (bank_6).mp ‹_›)
  | (exact (bank_6).mpr ‹_›)
  | (exact bank_6 (by assumption))
  | (simpa using bank_6 ‹_›)
  | (exact bank_7 ‹_›)
  | (exact (bank_7).mp ‹_›)
  | (exact (bank_7).mpr ‹_›)
  | (exact bank_7 (by assumption))
  | (simpa using bank_7 ‹_›)
  | (exact bank_8 ‹_›)
  | (exact (bank_8).mp ‹_›)
  | (exact (bank_8).mpr ‹_›)
  | (exact bank_8 (by assumption))
  | (simpa using bank_8 ‹_›)
  | (exact bank_9 ‹_›)
  | (exact (bank_9).mp ‹_›)
  | (exact (bank_9).mpr ‹_›)
  | (exact bank_9 (by assumption))
  | (simpa using bank_9 ‹_›)
  | (exact bank_10 ‹_›)
  | (exact (bank_10).mp ‹_›)
  | (exact (bank_10).mpr ‹_›)
  | (exact bank_10 (by assumption))
  | (simpa using bank_10 ‹_›)
  | (exact bank_11 ‹_›)
  | (exact (bank_11).mp ‹_›)
  | (exact (bank_11).mpr ‹_›)
  | (exact bank_11 (by assumption))
  | (simpa using bank_11 ‹_›)
  | (exact bank_12 ‹_›)
  | (exact (bank_12).mp ‹_›)
  | (exact (bank_12).mpr ‹_›)
  | (exact bank_12 (by assumption))
  | (simpa using bank_12 ‹_›)
  | (exact bank_13 ‹_›)
  | (exact (bank_13).mp ‹_›)
  | (exact (bank_13).mpr ‹_›)
  | (exact bank_13 (by assumption))
  | (simpa using bank_13 ‹_›)
  | (exact bank_14 ‹_›)
  | (exact (bank_14).mp ‹_›)
  | (exact (bank_14).mpr ‹_›)
  | (exact bank_14 (by assumption))
  | (simpa using bank_14 ‹_›)
  | (exact bank_15 ‹_›)
  | (exact (bank_15).mp ‹_›)
  | (exact (bank_15).mpr ‹_›)
  | (exact bank_15 (by assumption))
  | (simpa using bank_15 ‹_›)
  | (exact bank_16 ‹_›)
  | (exact (bank_16).mp ‹_›)
  | (exact (bank_16).mpr ‹_›)
  | (exact bank_16 (by assumption))
  | (simpa using bank_16 ‹_›)
  | (exact bank_17 ‹_›)
  | (exact (bank_17).mp ‹_›)
  | (exact (bank_17).mpr ‹_›)
  | (exact bank_17 (by assumption))
  | (simpa using bank_17 ‹_›)
  | (exact bank_18 ‹_›)
  | (exact (bank_18).mp ‹_›)
  | (exact (bank_18).mpr ‹_›)
  | (exact bank_18 (by assumption))
  | (simpa using bank_18 ‹_›)
  | (exact bank_19 ‹_›)
  | (exact (bank_19).mp ‹_›)
  | (exact (bank_19).mpr ‹_›)
  | (exact bank_19 (by assumption))
  | (simpa using bank_19 ‹_›)
  | (exact bank_20 ‹_›)
  | (exact (bank_20).mp ‹_›)
  | (exact (bank_20).mpr ‹_›)
  | (exact bank_20 (by assumption))
  | (simpa using bank_20 ‹_›)
  | (exact bank_21 ‹_›)
  | (exact (bank_21).mp ‹_›)
  | (exact (bank_21).mpr ‹_›)
  | (exact bank_21 (by assumption))
  | (simpa using bank_21 ‹_›)
  | (exact bank_22 ‹_›)
  | (exact (bank_22).mp ‹_›)
  | (exact (bank_22).mpr ‹_›)
  | (exact bank_22 (by assumption))
  | (simpa using bank_22 ‹_›)
  | (exact bank_23 ‹_›)
  | (exact (bank_23).mp ‹_›)
  | (exact (bank_23).mpr ‹_›)
  | (exact bank_23 (by assumption))
  | (simpa using bank_23 ‹_›)
  | (exact bank_24 ‹_›)
  | (exact (bank_24).mp ‹_›)
  | (exact (bank_24).mpr ‹_›)
  | (exact bank_24 (by assumption))
  | (simpa using bank_24 ‹_›)
  | (linarith [bank_5, bank_6, bank_7, bank_8, bank_9, bank_10, bank_11, bank_12, bank_13, bank_14, bank_15, bank_16, bank_17, bank_18, bank_19, bank_20, bank_21, bank_22, bank_23, bank_24])

#print axioms compose_cable_core_244_fmz_erdos891_campaign_001_R010_L1_a1r2
