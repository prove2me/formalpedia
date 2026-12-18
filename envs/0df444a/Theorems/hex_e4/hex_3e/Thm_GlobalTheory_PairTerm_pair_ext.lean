-- Prove2me | Theorems.hex_e4.hex_3e.Thm_GlobalTheory_PairTerm_pair_ext
-- name    : GlobalTheory.PairTerm.pair_ext
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T07:15:44.293485+00:00
-- url     : https://prove2.me/theorems/e43e1681-9303-55e7-9b39-7cc4fd7c54e8
-- title:
--   Pair Term: pair ext
-- statement:
--   The Pair Term construction uses the pair ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TerminalChainOfHyp.lean#L84-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TerminalChainOfHyp.lean#L84-L116

import Mathlib
import Definitions.hex_96.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasChainW
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_12.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VdivLnIdFalse
import Definitions.hex_ac.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairStatementOfHeightAlterationStatement
import Definitions.hex_1e.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialNumeratorLinearExtension
import Definitions.hex_d0.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TerminalChainOfHyp
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_59.hex_bd.Thm_Formalism_DivisionValues_GluingInclusion_lg
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_Chow_IsBlockHomogeneous_rename
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_d0.hex_83.Thm_GlobalTheory_FlagEmb_LeftInv_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_b2.hex_5e.Thm_GlobalTheory_HTMap_Val_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_06.hex_c0.Thm_GlobalTheory_PrincipalIntegral_sym
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_fb.hex_cb.Thm_GlobalTheory_ShFam_Descent_Rep_map
import Theorems.hex_e7.hex_5d.Thm_GlobalTheory_ShFam_Descent_Val_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_e6.hex_00.Thm_GlobalTheory_ZJ_Core_Test_cl
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PairTerm
variable {L A Cp ι : Type} [Fintype Cp] [Fintype ι]

theorem GlobalTheory.PairTerm.pair_ext (num : Cp → Multiset A → ℝ) (sym : Bool × L → A) (d : ℕ) (Z : ι → ITh)
    (cl : ∀ la, Bool × L → (Z la).Ch) (Dv : ∀ la, (Z la).VDiv) (lg : ℝ) (w cv : ι → ℝ) (l : L)
    (h : ∀ ν : Fin d → Bool × L, ∑ c, (num c (sym (false, l) ::ₘ Finset.univ.val.map fun i => sym (ν i)) -
      num c (sym (true, l) ::ₘ Finset.univ.val.map fun i => sym (ν i))) =
      lg * ∑ la, w la * ((((Z la).capDeg (Dv la) (∏ i, cl la (ν i)) : ℚ) : ℝ) / cv la))
    (P : MvPolynomial (Bool × L) ℚ) (hP : P.IsHomogeneous d) :
    ∑ c, numL (num c) (d + 1) (rename sym (toR ((X (false, l) - X (true, l)) * P))) =
      lg * ∑ la, w la * ((((Z la).capDeg (Dv la) (aeval (cl la) P) : ℚ) : ℝ) / cv la) := by sorry
