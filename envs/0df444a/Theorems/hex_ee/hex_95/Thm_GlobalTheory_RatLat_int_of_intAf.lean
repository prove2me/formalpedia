-- Prove2me | Theorems.hex_ee.hex_95.Thm_GlobalTheory_RatLat_int_of_intAf
-- name    : GlobalTheory.RatLat.int_of_intAf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T21:57:10.915813+00:00
-- url     : https://prove2.me/theorems/ee95d70f-d026-5e46-a6f9-e4f3802a0fd9
-- title:
--   Rat Lat: int of int Af
-- statement:
--   The Rat Lat construction uses the int of int Af property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MemLatticeOfRationalMemCompletionAllPlaces.lean#L85-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MemLatticeOfRationalMemCompletionAllPlaces.lean#L85-L90

import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacua
import Definitions.hex_f2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemHomLatticeCompletionIffSupportedMaps
import Definitions.hex_81.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemLatticeOfRationalMemCompletionAllPlaces
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt intAt latV latA)
noncomputable section
open GlobalTheory GlobalTheory.RatLat
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum

theorem GlobalTheory.RatLat.int_of_intAf {F : Type} [Field F] [NumberField F] (f : F) (h : algebraMap F (Af F) f ∈ intAf F) :
    f ∈ (algebraMap (𝓞 F) F).range := by sorry
