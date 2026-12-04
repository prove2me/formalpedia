-- Prove2me | Theorems.hex_dc.hex_c6.Thm_PositivityTheory_SiegelWeilFormula_Gen_WQ_lpack
-- name    : PositivityTheory.SiegelWeilFormula.Gen.WQ.lpack
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T18:03:31.552746+00:00
-- url     : https://prove2.me/theorems/dcc6dd06-6b6e-5426-a00d-6e33775d8d80
-- title:
--   WQ: lpack
-- statement:
--   The WQ construction uses the lpack property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WhittakerEqualRank/MulDivCancelOfEq.lean#L38-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WhittakerEqualRank/MulDivCancelOfEq.lean#L38-L138

import Definitions.hex_07.hex_8d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerEqualRank_LamTendsto
import Definitions.hex_77.hex_59.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerEqualRank_MulDivCancelOfEq
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Gen PositivityTheory.SiegelWeilFormula.Gen.WQ
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.Rg.Sw Filter PositivityTheory.SiegelWeilFormula.Gen.W
open scoped TensorProduct Matrix Topology Classical

theorem PositivityTheory.SiegelWeilFormula.Gen.WQ.lpack (hLO : LOrd) {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (hcm : IsCMExt F E σ) (S : Finset (HeightOneSpectrum (𝓞 F))) (N : ℕ) (hN : 1 ≤ N) :
    ∃ K : ℂ → ℂ, MeromorphicOn K Set.univ ∧ AnalyticAt ℂ K 0 ∧
      (∀ z : ℂ, 0 < z.re →
        HasProd (fun v : {v // v ∉ S} => unrX N N (eSp E v.1) (Ideal.absNorm v.1.asIdeal) z) (K z)) ∧
      ∃ lam P : ℂ,
        Tendsto (fun s : ℝ => ∏' v : HeightOneSpectrum (𝓞 F),
          (1 - eSp E v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-(s : ℂ)))) (𝓝[>] 1) (𝓝 lam) ∧
        HasProd (fun v : {v // v ∉ S} => unrX N N (eSp E v.1) (Ideal.absNorm v.1.asIdeal) 0 /
          (1 - eSp E v.1 / (Ideal.absNorm v.1.asIdeal : ℂ))) P ∧
        K 0 * ∏ v ∈ S, (1 - eSp E v / (Ideal.absNorm v.asIdeal : ℂ)) = lam * P := by sorry
