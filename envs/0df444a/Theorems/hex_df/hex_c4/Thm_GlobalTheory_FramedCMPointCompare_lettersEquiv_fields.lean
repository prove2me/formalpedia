-- Prove2me | Theorems.hex_df.hex_c4.Thm_GlobalTheory_FramedCMPointCompare_lettersEquiv_fields
-- name    : GlobalTheory.FramedCMPointCompare.lettersEquiv_fields
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:17:43.904563+00:00
-- url     : https://prove2.me/theorems/dfc45c73-6752-5a25-9ddf-07eb9304bc4f
-- title:
--   Framed CMPoint Compare: letters Equiv fields
-- statement:
--   The Framed CMPoint Compare construction uses the letters Equiv fields property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ClausesIffExistsUnique.lean#L108-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ClausesIffExistsUnique.lean#L108-L112

import Mathlib
import Definitions.hex_d0.hex_99.Def_Formalism_LocalToGlobal_ProjectiveLattices_RosatiLatticeNorms_LamPtClauses
import Definitions.hex_8f.hex_61.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostSize
import Definitions.hex_ef.hex_a6.Def_Development_AbelianVarietyTheory_BlockTheory_EvidentLattices_LatticeLetterSources
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RigidifiedSectionCorrespondenceExistsUniqueNonva
import Definitions.hex_d0.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LatticeEqSpanHostIdealSmul
import Definitions.hex_a2.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ClausesIffExistsUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.abelian₂ Formalism.BasicNotions
open ReciprocityTheory.ChartRestriction.G.FD (Data DataX Frame LamBasis fdeg)
open GlobalTheory.SecTransport GlobalTheory.SecTieEx
open GlobalTheory GlobalTheory.FramedCMPointCompare
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {l : Level H} {c : Coeff l}
variable [StarRing (𝓞 E)] {nΨ n' : ℕ}
variable {o : LamObj c nΨ n'}

theorem GlobalTheory.FramedCMPointCompare.lettersEquiv_fields (L : LamLetters o) :
    (lettersEquiv o L).m = L.m ∧ HEq (lettersEquiv o L).e L.e ∧
      (∀ k, (lettersEquiv o L).src k = srcEquiv o (L.src k)) ∧ (lettersEquiv o L).U = L.U ∧
      (lettersEquiv o L).ℓ = L.ℓ := by sorry
