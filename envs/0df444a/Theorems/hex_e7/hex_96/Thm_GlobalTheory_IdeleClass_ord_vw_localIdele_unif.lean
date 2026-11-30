-- Prove2me | Theorems.hex_e7.hex_96.Thm_GlobalTheory_IdeleClass_ord_vw_localIdele_unif
-- name    : GlobalTheory.IdeleClass.ord_vw_localIdele_unif
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:05:20.27313+00:00
-- url     : https://prove2.me/theorems/e796c257-4559-558a-afa1-5731f77093c3
-- title:
--   Idele Class: ord vw local Idele unif
-- statement:
--   The Idele Class construction uses the ord vw local Idele unif property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIdeleClassGroupHomOpenKernel.lean#L73-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIdeleClassGroupHomOpenKernel.lean#L73-L85

import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexUnitIdlSup
import Definitions.hex_f1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitOpenAndCongrOpen
import Definitions.hex_f2.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIdeleClassGroupHomOpenKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host GlobalTheory.HeckeGal
noncomputable section
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.IdeleClass
variable (E : Type) [Field E] [NumberField E]
open Classical

theorem GlobalTheory.IdeleClass.ord_vw_localIdele_unif (v : HeightOneSpectrum (𝓞 E)) (x : (v.adicCompletion E)ˣ)
    (hx : IsUnifAt v x) (w : HeightOneSpectrum (𝓞 E)) :
    GlobalTheory.Idele.ord_vw (GlobalTheory.Mem.UnitIndex.finIdele E (localIdele E v x)) w =
      if v = w then 1 else 0 := by sorry
