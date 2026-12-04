-- Prove2me | Theorems.hex_dc.hex_eb.Thm_GlobalTheory_SelmerLevel_lenN_selG
-- name    : GlobalTheory.SelmerLevel.lenN_selG
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T21:45:55.60289+00:00
-- url     : https://prove2.me/theorems/dceb46e0-756e-58af-9bd6-e44eae3d6b33
-- title:
--   Selmer Level: len N sel G
-- statement:
--   The Selmer Level construction uses the len N sel G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CompatibleCoboundaries.lean#L424-L440
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CompatibleCoboundaries.lean#L424-L440

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_8a.hex_de.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthBaseChangeQuotientOfMapMaximalIdeal
import Definitions.hex_72.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompatibleCoboundaries
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SelmerLevel
open Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen Formalism.GaloisCohomology
variable {D : D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N} (bkP : BKPh X)
  (i : X.Tw) (s : X.Sig i)

theorem GlobalTheory.SelmerLevel.lenN_selG {O O' : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CommRing O']
    [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O'] [FaithfulSMul O O'] [Module.Finite O O']
    (φ : X.O0 i →+* O) (hφ : Function.Injective φ) (Q : Finset (HeightOneSpectrum (𝓞 D.host.E)))
    (l : ℕ) :
    lenN O' l (selG bkP i s ((algebraMap O O').comp φ) Q) = lenN O l (selG bkP i s φ Q) := by sorry
