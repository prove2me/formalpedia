-- Prove2me | Theorems.hex_ae.hex_f8.Thm_mme_dwz_positive_134_original_profile_value_above_ledger_rate
-- name    : mme_dwz_positive_134_original_profile_value_above_ledger_rate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-09-21T17:15:43.195976+00:00
-- url     : https://prove2.me/theorems/aef89663-c7de-4fe1-83e6-a07368d8a1cc
-- title:
--   Positive fourth component T_{1,3,4}: original-profile value above the ledger rate
-- statement:
--   Let $T_{1,3,4}$ be the actual canonical $(1,3,4)$ constituent of the fourth power of the Coppersmith–Winograd tensor $CW_5$, over an arbitrary field. Retain the original rational prescribed Z-split profile of released object 151. Its Z-coordinate is $k = 4$, so the profile records the left grade $k_1 \in \{0,\dots,4\}$, with denominator $D = 10^{30}$ and count vector
--
--   $$(15464618093589756823253913,\ 72089434438510093271636731687,\ 855790219898924325342553259309,\ 72089416398130957534313182364,\ 15464646341034094673572727).$$
--
--   At $\tau = 790643/1000000$, the restriction-based six-symmetrized value certificate for this exact profile is at least
--
--   $$\exp\!\left(\frac{384934985743}{62500000000}\right).$$
--
--   Explicitly, every positive strict lower base has actual finite direct sums of matrix-multiplication tensors restricting from the six-symmetrizations of prescribed powers at arbitrarily large compatible lengths $Dm$, with total $\tau$-weight at least that base raised to $6Dm$. The original profile is unchanged.
--
--   This is the object-151 value endpoint strictly above (by $10^{-9}$) the rate of the More-Asymmetry re-emitted scalar ledger (its `rateFloor` for this row), as needed to pass to ordinary six-symmetrized values. It does not assert that the full fourth-power surplus or the final matrix-multiplication exponent bound has been completed.
-- source:
--   Duan-Wu-Zhou fourth-power recursive construction (https://arxiv.org/html/2210.10173v5, section 7) combined with the More-Asymmetry regional extraction (https://arxiv.org/html/2404.16349v2, section 6). Exact finite or asymptotic-rate statement as written; no exponent claim.

import Definitions.hex_ec.hex_a4.Def_mme_dwz_positive_134_regional_profile_data
import Definitions.hex_df.hex_18.Def_mme_complete_split_cw_fourth_labels

open MME MME.StothersFourth MME.CompleteSplit.CWFourth MME.DWZRestrictedValue
universe u
set_option autoImplicit false

theorem mme_dwz_positive_134_original_profile_value_above_ledger_rate {K : Type u} [Field K] :
    HasPrescribedZSixRestrictionValueAtLeast
      (cwFourthConstituent K 5 1 3 4)
      (constituentBasis K 5 1 3 4 2)
      (fun a : LiftedCoarseCoordinate.{u} 5 4 ↦ cwSquarePairGrade 5 a.down.val.1)
      DWZPositiveComponent134.parentProfile
      (790643 / 1000000) (Real.exp (384934985743 / 62500000000)) := by sorry
