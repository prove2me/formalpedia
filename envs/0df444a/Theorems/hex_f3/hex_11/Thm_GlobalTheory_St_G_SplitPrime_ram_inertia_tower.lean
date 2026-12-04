-- Prove2me | Theorems.hex_f3.hex_11.Thm_GlobalTheory_St_G_SplitPrime_ram_inertia_tower
-- name    : GlobalTheory.St.G.SplitPrime.ram_inertia_tower
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T10:56:41.425692+00:00
-- url     : https://prove2.me/theorems/f3118c50-5310-5942-b67f-6718bc623475
-- title:
--   Split Prime: ram inertia tower
-- statement:
--   The Split Prime construction uses the ram inertia tower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CmFieldSplitCompletelyPlaceStructure.lean#L77-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CmFieldSplitCompletelyPlaceStructure.lean#L77-L92

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Definitions.hex_50.hex_3b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Tjcosets
import Definitions.hex_03.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CmFieldSplitCompletelyPlaceStructure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.SplitPrime
open Formalism.MainNotions.Gaps.LevGap Formalism.MainNotions.Gaps.LG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.St.G.SplitPrime.ram_inertia_tower (p : ℕ) (hp : p.Prime) (hs : SplitsIn E p) (v : Ideal (𝓞 F)) [v.IsPrime]
    (hv : (p : 𝓞 F) ∈ v) (w : Ideal (𝓞 E)) [hw : w.IsPrime] [hl : w.LiesOver v] :
    (v.ramificationIdx ℤ = 1 ∧ v.inertiaDeg ℤ = 1) ∧
      w.ramificationIdx (𝓞 F) = 1 ∧ w.inertiaDeg (𝓞 F) = 1 := by sorry
