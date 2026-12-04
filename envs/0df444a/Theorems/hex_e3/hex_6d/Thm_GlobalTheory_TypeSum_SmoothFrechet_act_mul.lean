-- Prove2me | Theorems.hex_e3.hex_6d.Thm_GlobalTheory_TypeSum_SmoothFrechet_act_mul
-- name    : GlobalTheory.TypeSum.SmoothFrechet.act_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T18:28:38.716719+00:00
-- url     : https://prove2.me/theorems/e36d2fea-1fdf-5f4b-b499-c9b7c75d64bf
-- title:
--   Smooth Frechet: act mul
-- statement:
--   The Smooth Frechet construction uses the act mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SmoothVectorsModerateGrowthSmoothFrechetRep.lean#L65-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SmoothVectorsModerateGrowthSmoothFrechetRep.lean#L65-L71

import Mathlib
import Definitions.hex_63.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDwLeSobNorm
import Definitions.hex_58.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalLog
import Definitions.hex_02.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsClosedDerivativeFamiliesModerateGrowthStatement
import Definitions.hex_ca.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothVectorsModerateGrowthSmoothFrechetRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined GlobalTheory.TypeSum
open scoped InnerProductSpace Topology
open GlobalTheory GlobalTheory.TypeSum GlobalTheory.TypeSum.SmoothFrechet
variable {n : ℕ} {ε : Fin n → Bool} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ρ : Mx n → (E →L[ℂ] E)}

theorem GlobalTheory.TypeSum.SmoothFrechet.act_mul (h : ModRep ε ρ) {a b c : Mx n} (ha : a ∈ UJset ε) (hb : b ∈ UJset ε) (hc : c ∈ UJset ε)
    (e : c = a * b) (v : Fam ε ρ) : act h hc v = act h ha (act h hb v) := by sorry
