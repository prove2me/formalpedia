-- Prove2me | Theorems.hex_f9.hex_6d.Thm_GlobalTheory_ConeInfMeasB_continuous_coneInfInt
-- name    : GlobalTheory.ConeInfMeasB.continuous_coneInfInt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T00:24:17.060488+00:00
-- url     : https://prove2.me/theorems/f96dc68e-0180-5265-af4f-5b7fb7d9b8fb
-- title:
--   Cone Inf Meas B: continuous cone Inf Int
-- statement:
--   The Cone Inf Meas B construction uses the continuous cone Inf Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigurationBTriplesReconfiguration.lean#L24-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigurationBTriplesReconfiguration.lean#L24-L49

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_ff.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeIntZero
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_78.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerGlobalEval
import Definitions.hex_c9.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalPartProduct
import Definitions.hex_1f.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigurationBTriplesReconfiguration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ConeSoB GlobalTheory.ThK.ConeEuler GlobalTheory.UnrEuler
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ConeInfMeasB
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open GlobalTheory.ConeArchB GlobalTheory.XTermDecay

theorem GlobalTheory.ConeInfMeasB.continuous_coneInfInt (hP : GlobalTheory.FunPr.Hypotheses₂) (B : Base F E) {a b : ℕ} {G : Geo σ a (b + 2)}
    (H : Plane E (b + 2) b) (H' : Plane E (a + (b + 2)) (a + b)) {X : Chars F E} {om : Rep σ G.V G.W}
    {om' : Rep σ G.V' G.W} (hT : IsTriple B G X om om')
    (ei : SInf F (Fin (b + 2) × Fin (a + (b + 2))) →L[ℂ] SInf F (Fin b × Fin (a + b)))
    (K : Subgroup (UA σ G.V'.J)) (z : ℕ) (f : SInf F (Fin (b + 2) × Fin (a + (b + 2)))) :
    Continuous fun q : KAt K (evI F) × idelesAt E (evI F) =>
      coneInfInt B G.M' om' ei (shiftB σ H H') X.ν z f q.1.1 q.2.1 := by sorry
