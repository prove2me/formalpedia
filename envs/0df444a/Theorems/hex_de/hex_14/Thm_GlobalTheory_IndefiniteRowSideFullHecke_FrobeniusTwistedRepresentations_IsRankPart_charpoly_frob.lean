-- Prove2me | Theorems.hex_de.hex_14.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FrobeniusTwistedRepresentations_IsRankPart_charpoly_frob
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.FrobeniusTwistedRepresentations.IsRankPart.charpoly_frob
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:32:34.272737+00:00
-- url     : https://prove2.me/theorems/de14af3a-741c-526a-a6a6-7063309688b5
-- title:
--   Is Rank Part: charpoly frob
-- statement:
--   The Is Rank Part construction uses the charpoly frob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ThetaLiftGeometry/FrobeniusRankParts.lean#L50-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ThetaLiftGeometry/FrobeniusRankParts.lean#L50-L57

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_4f.hex_b3.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_FrobeniusRankParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.FrobeniusTwistedRepresentations
open Formalism.BasicNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂)

theorem GlobalTheory.IndefiniteRowSideFullHecke.FrobeniusTwistedRepresentations.IsRankPart.charpoly_frob {i : N.Loc} {x : N.X i} {ρ' : G H.E N.Om →* GL (Fin R.r) (N.O i)}
    (h : IsRankPart N i x ρ') {r : G H.E N.Om →* GL (Fin R.nV) (N.O i)} (hr : IsHeckeGalois N i x r)
    {w : PlE H} (hw : SplitOut N i w) {B : ValuationSubring N.Om} {σ : G H.E N.Om}
    (hB : IsPlaceOver (F := H.E) B w) (hσ : IsFrob (F := H.E) B (normV w) σ) :
    ((r σ : GL (Fin R.nV) (N.O i)) : Matrix (Fin R.nV) (Fin R.nV) (N.O i)).charpoly =
      ((ρ' σ : GL (Fin R.r) (N.O i)) : Matrix (Fin R.r) (Fin R.r) (N.O i)).charpoly *
        ∏ c ∈ Finset.Icc 1 R.t, (X - C ((N.chi i c σ : (N.O i)ˣ) : N.O i)) := by sorry
