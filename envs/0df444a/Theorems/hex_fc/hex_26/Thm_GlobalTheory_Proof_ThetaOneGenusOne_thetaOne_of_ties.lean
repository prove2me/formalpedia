-- Prove2me | Theorems.hex_fc.hex_26.Thm_GlobalTheory_Proof_ThetaOneGenusOne_thetaOne_of_ties
-- name    : GlobalTheory.Proof.ThetaOneGenusOne.thetaOne_of_ties
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:57:38.060146+00:00
-- url     : https://prove2.me/theorems/fc261a21-aeeb-57f4-9d41-b33b0be79734
-- title:
--   Theta One Genus One: theta One of ties
-- statement:
--   The Theta One Genus One construction uses the theta One of ties property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ThetaOneGenusOne.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ThetaOneGenusOne.lean#L11-L14

import Mathlib
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_8f.hex_72.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HoweThetaLiftComponents
import Definitions.hex_b7.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HoweDualityUpwardOfLocalThetaSplitPlacesStatement
import Definitions.hex_24.hex_74.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaOneGenusOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.ThetaOneGenusOne

theorem GlobalTheory.Proof.ThetaOneGenusOne.thetaOne_of_ties : ∀ (D : D7), (∀ i : D.nd.Loc, GlobalTheory.RowCopy.LamPos D (D.nd.mu i) (D.nd.j i)) → (∀ i, GlobalTheory.RowTie.PairLift D.nd D.naut i) → (∀ i, GlobalTheory.ThetaExh.TypeOrth D.nd D.naut i) → (∀ i, GlobalTheory.RowTie.BCEx D.nd D.naut i) → (∀ i, GlobalTheory.RowTie.SplitBC D.nd D.naut i) → (∀ i, GlobalTheory.RowTie.RepOfLoc D.nd D.naut i) → GlobalTheory.RowCopy.ThetaOne D := by sorry
