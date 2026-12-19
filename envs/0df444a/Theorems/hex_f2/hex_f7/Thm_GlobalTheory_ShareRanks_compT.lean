-- Prove2me | Theorems.hex_f2.hex_f7.Thm_GlobalTheory_ShareRanks_compT
-- name    : GlobalTheory.ShareRanks.compT
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:32:19.101648+00:00
-- url     : https://prove2.me/theorems/f2f7759d-b71d-5560-8f45-34c8e3119202
-- title:
--   Share Ranks: comp T
-- statement:
--   The Share Ranks construction uses the comp T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwoLevelFlagDomainCuspFormRanksShiftedWeights.lean#L186-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwoLevelFlagDomainCuspFormRanksShiftedWeights.lean#L186-L206

import Mathlib
import Definitions.hex_c3.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsArchOne
import Definitions.hex_c0.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_SmallUnipotentElements
import Definitions.hex_b3.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotallyRealDegreeAndChartDimensionEq
import Definitions.hex_f3.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCuspFormIndependentTranslatesStatement
import Definitions.hex_94.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerRankCuspFormsDetWeightOneComponentStatement
import Definitions.hex_59.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroBoundedSectionShiftedWeightStatement
import Definitions.hex_0a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardIndependentBoundedSectionsShiftedWeightLeStatement
import Definitions.hex_7a.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoBinomialRatioBoundsStatement
import Definitions.hex_7b.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoLevelFlagDomainCuspFormRanksShiftedWeights
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds GlobalTheory.ShareOn
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShareRanks
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.ShareRanks.compT (X : DataX E r) {Ψ : Finset (E →+* ℂ)} (hΨ : X.Ψ = Ψ) (G : Matrix (Fin r) (Fin r) E) (p0 : ℕ)
    (hG : X.Gm = G) (hp : X.p0 = p0) (L Fp : Wt Ψ r) (T s : ℕ)
    (hA : ArchOne X.toData (castWt hΨ L) (castWt hΨ Fp) T) (h0 : 0 < p0) (h1 : p0 < r)
    (hg1 : GapsGe p0 L 1) (hg2 : PairGe L (1.9 * T))
    (hg3 : GapsGe p0 (Fp - kLog Ψ r - (nd X.toData + 2) • L) 0)
    (hg4 : PairGe (Fp - kLog Ψ r - (nd X.toData + 2) • L) 1) (hs : Even s) (hsT : s ≤ T)
    (u : Frame Ψ r → ℂ) (hu : (fun y => u (castFrame hΨ y)) ∈ X.SS (castWt hΨ (deMul Ψ r p0 s)))
    (hu0 : ∃ y ∈ X.dom, u (castFrame hΨ y) ≠ 0) :
    ∃ δ : ℕ, (2 ≤ nd X.toData ∧ 11 * nd X.toData ^ 2 ≤ T) ∧ UpC X.toData hΨ G p0 (Fp + T • L) (δ * (T + 2 * nd X.toData + 6).choose (nd X.toData)) ∧
      UpC X.toData hΨ G p0 (Fp + T • L - deMul Ψ r p0 s) (δ * (T + 2 * nd X.toData + 6).choose (nd X.toData)) ∧
      UpC X.toData hΨ G p0 (Fp + T • L + 2 • deMul Ψ r p0 s)
        (δ * (T + 3 * nd X.toData + 10).choose (nd X.toData)) ∧
      LowC X.toData hΨ G p0 (Fp + T • L - deMul Ψ r p0 s) (δ * (T + nd X.toData).choose (nd X.toData)) := by sorry
