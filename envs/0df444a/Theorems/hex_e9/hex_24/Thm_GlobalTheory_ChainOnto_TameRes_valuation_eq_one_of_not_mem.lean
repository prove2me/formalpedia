-- Prove2me | Theorems.hex_e9.hex_24.Thm_GlobalTheory_ChainOnto_TameRes_valuation_eq_one_of_not_mem
-- name    : GlobalTheory.ChainOnto.TameRes.valuation_eq_one_of_not_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T16:35:22.457681+00:00
-- url     : https://prove2.me/theorems/e924895c-da24-5b94-9ada-e57a2e1fc308
-- title:
--   Tame Res: valuation eq one of not mem
-- statement:
--   The Tame Res construction uses the valuation eq one of not mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HeckeCharTameAtOfFactorsThroughResidue.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HeckeCharTameAtOfFactorsThroughResidue.lean#L24-L26

import Mathlib
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_84.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeckeCharTameAtOfFactorsThroughResidue
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Filter Topology
open GlobalTheory GlobalTheory.ChainOnto GlobalTheory.ChainOnto.TameRes
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.ChainOnto.TameRes.valuation_eq_one_of_not_mem (P : HeightOneSpectrum (𝓞 E)) (s : 𝓞 E) (hs : s ∉ P.asIdeal) :
    P.valuation E (algebraMap (𝓞 E) E s) = 1 := by sorry
