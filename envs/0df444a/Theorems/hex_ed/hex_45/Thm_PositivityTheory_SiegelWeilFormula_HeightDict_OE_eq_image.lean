-- Prove2me | Theorems.hex_ed.hex_45.Thm_PositivityTheory_SiegelWeilFormula_HeightDict_OE_eq_image
-- name    : PositivityTheory.SiegelWeilFormula.HeightDict.OE_eq_image
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:29:01.512594+00:00
-- url     : https://prove2.me/theorems/ed45cdbc-b99f-596f-bc03-d12e23539eb8
-- title:
--   Height Dict: OE eq image
-- statement:
--   The Height Dict construction uses the OE eq image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/HeightLattices/IsModuleTopologyTens.lean#L18-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/HeightLattices/IsModuleTopologyTens.lean#L18-L49

import Definitions.hex_d1.hex_2b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerCovolume_InFrameForm
import Definitions.hex_eb.hex_40.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_HeightLattices_VolImageMulVec
import Definitions.hex_3d.hex_ac.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_AdeleLC
import Definitions.hex_4a.hex_23.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_HeightLattices_IsModuleTopologyTens
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_73.hex_27.Thm_GlobalTheory_Orb_IsGroupCoord_pi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open PositivityTheory.SiegelWeilFormula.KWhit.Ht
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.HeightDict
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem PositivityTheory.SiegelWeilFormula.HeightDict.OE_eq_image (v : HeightOneSpectrum (𝓞 F)) :
    (OE E v : Set (v.adicCompletion F ⊗[F] E)) =
      (fun c : Module.Free.ChooseBasisIndex ℤ (𝓞 E) → v.adicCompletion F =>
        ∑ j, c j ⊗ₜ[F] ((RingOfIntegers.basis E j : 𝓞 E) : E)) ''
        Set.pi Set.univ (fun _ => (v.adicCompletionIntegers F : Set (v.adicCompletion F))) := by sorry
