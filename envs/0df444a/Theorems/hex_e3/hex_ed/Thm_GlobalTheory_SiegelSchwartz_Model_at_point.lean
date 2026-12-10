-- Prove2me | Theorems.hex_e3.hex_ed.Thm_GlobalTheory_SiegelSchwartz_Model_at_point
-- name    : GlobalTheory.SiegelSchwartz.Model.at_point
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T05:41:38.13355+00:00
-- url     : https://prove2.me/theorems/e3ed5139-32ba-53e0-a797-11c144785b7b
-- title:
--   Model: at point
-- statement:
--   The Model construction uses the at point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/LeftInvTerm.lean#L103-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/LeftInvTerm.lean#L103-L110

import Mathlib
import Definitions.hex_4a.hex_1b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__WeilSiegelFormula_8ab34a23f7f69cc1
import Definitions.hex_c3.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_FirstClauseRankZero
import Definitions.hex_3d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HypsSatisfiable
import Definitions.hex_3c.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ShiftedAdditiveCharacterArchimedeanParameters
import Definitions.hex_ce.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelParabolicUnnMatrixBlockUpperTriangular
import Definitions.hex_0c.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LeftInvTerm_8490c51f15d16bc2
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SiegelSchwartz GlobalTheory.SiegelSchwartz.Model
open GlobalTheory.StdUnn
variable {D : D7} {n : ℕ}

theorem GlobalTheory.SiegelSchwartz.Model.at_point (H : GlobalTheory.Published.WeilSiegelFormula) {V : HSp D} (hn : 1 ≤ n) (hm : 2 * n < V.rank) {ψ χ θ μ 𝓕}
    (hψ : IsCharAF D.host.F ψ) (hχ : IsHeckeChar D χ) (hr : ResEta D χ V.rank) (hθ : IsInfFam θ)
    (hμ : IsCovolOne (ratMx D V.rank n) μ 𝓕) {ω : G D n →* Module.End ℂ (schwartzA θ V.rank n)}
    (hω : IsWeilSch ψ χ θ V μ ω) (ν : Measure (GA D V)) (hν : ν.IsHaarMeasure) (Φ : schwartzA θ V.rank n) (g : G D n) :
    Eis.cosetSum (P D n) (GF D n) (fun γ => (ω γ Φ).1 0) g = thetaInt ω ν Φ g := by sorry
