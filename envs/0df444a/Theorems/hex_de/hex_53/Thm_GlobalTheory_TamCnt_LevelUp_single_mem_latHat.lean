-- Prove2me | Theorems.hex_de.hex_53.Thm_GlobalTheory_TamCnt_LevelUp_single_mem_latHat
-- name    : GlobalTheory.TamCnt.LevelUp.single_mem_latHat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:53:52.447363+00:00
-- url     : https://prove2.me/theorems/de539b99-24f1-5412-a035-d6c4db0bedfa
-- title:
--   Level Up: single mem lat Hat
-- statement:
--   The Level Up construction uses the single mem lat Hat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemNextCongruenceOfLocal.lean#L75-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemNextCongruenceOfLocal.lean#L75-L84

import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_a3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulVecMemGenLatSmul
import Definitions.hex_ad.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocHomVal
import Definitions.hex_60.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNextCongruenceOfLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published
open GlobalTheory GlobalTheory.TamCnt GlobalTheory.TamCnt.LevelUp
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {M : ℕ}

theorem GlobalTheory.TamCnt.LevelUp.single_mem_latHat (v : HeightOneSpectrum (𝓞 F)) (L : Set (Fin M → E)) {y : Fin M → Fv F v ⊗[F] E}
    (hy : y ∈ compLat v L) :
    (fun i => TensorProduct.map (singleL v) LinearMap.id (y i)) ∈ latHat F E L := by sorry
