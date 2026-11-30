-- Prove2me | Theorems.hex_f9.hex_20.Thm_GlobalTheory_Eis_Conv_CovSkew_psi_split
-- name    : GlobalTheory.Eis.Conv.CovSkew.psi_split
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:15:31.094732+00:00
-- url     : https://prove2.me/theorems/f920c492-f63d-5517-b8d9-fede8fea03d4
-- title:
--   Cov Skew: psi split
-- statement:
--   The Cov Skew construction uses the psi split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SkewHermitianAdelicCoverOfAdeleCover.lean#L105-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SkewHermitianAdelicCoverOfAdeleCover.lean#L105-L118

import Mathlib
import Definitions.hex_56.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValHalfInf
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_2e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CocompactTensor
import Definitions.hex_ef.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SkewHermitianAdelicCoverOfAdeleCover
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.Doubling GlobalTheory.Eis.Conv
noncomputable section
open GlobalTheory GlobalTheory.Eis GlobalTheory.Eis.Conv GlobalTheory.Eis.Conv.CovSkew
variable {F E : Type} [Field F] [Field E] [Algebra F E] {R : Type} [CommRing R] [Algebra F R]

theorem GlobalTheory.Eis.Conv.CovSkew.psi_split (δ : E) (x x' : F) (y y' t w w' : R) :
    psi δ (algebraMap F R x + y + t * w) (algebraMap F R x' + y' + t * w')
      = inclR (F := F) R ((x - x') • (1 : E) + (x + x') • δ) + psi δ y y'
        + algebraMap R (R ⊗[F] E) t * psi δ w w' := by sorry
