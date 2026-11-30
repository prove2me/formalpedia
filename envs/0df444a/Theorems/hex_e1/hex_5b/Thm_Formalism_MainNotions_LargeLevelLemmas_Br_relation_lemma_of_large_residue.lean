-- Prove2me | Theorems.hex_e1.hex_5b.Thm_Formalism_MainNotions_LargeLevelLemmas_Br_relation_lemma_of_large_residue
-- name    : Formalism.MainNotions.LargeLevelLemmas.Br.relation_lemma_of_large_residue
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T19:48:01.231006+00:00
-- url     : https://prove2.me/theorems/e15b965a-723e-4e61-ab9d-0935130666d7
-- title:
--   Br: relation lemma of large residue
-- statement:
--   The Br construction uses the relation lemma of large residue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondPropositionEveryLocalisation.lean#L575-L665
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondPropositionEveryLocalisation.lean#L575-L665

import Definitions.hex_77.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_LargeLevelLemmas
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
import Definitions.hex_26.hex_3a.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_LemmaDetPoly
import Definitions.hex_7f.hex_1c.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_BridgeDet
import Definitions.hex_82.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionEveryLocalisation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.LargeLevelLemmas
open Formalism.MainNotions.LargeLevelLemmas.Br
open Formalism.NG Matrix Module Kronecker
open Formalism.MainNotions.N
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) {i : N.Loc}
variable (r : N.X i → (GE N →* GL (Fin R.nV) (N.O i)))
  (ρ : N.X i → (GE N →* GL (Fin R.r) (N.O i))) (π : N.X i) (S : IdempotentChoiceData N i)

theorem Formalism.MainNotions.LargeLevelLemmas.Br.relation_lemma_of_large_residue (hG : GoodCongruenceObjects N r ρ π S) (g : ℕ)
    (hcard : ((g * R.nV : ℕ) : Cardinal) < Cardinal.mk (kk N i))
    (Rel : Set (Fin g → S.X' → MatN N i))
    (hRel : ∀ θ ∈ Rel, ∀ j, InR' N r S (θ j)) (h0 : 0 ∈ Rel)
    (hadd : ∀ θ ∈ Rel, ∀ θ' ∈ Rel, θ + θ' ∈ Rel)
    (hmul : ∀ a, InR' N r S a → ∀ θ ∈ Rel, (fun j => a * θ j) ∈ Rel)
    (hne : ∀ x', S.p x' ∉ N.Z i → ∃ v : Fin g → Fin R.nV → KK N i, v ≠ 0 ∧
      ∀ θ ∈ Rel, ∑ j, ((θ j x').map (toK N i)).mulVec (v j) = 0)
    (hfρ : Module.length (N.O i) ↥(homRho N S Rel) < ⊤)
    (hfχ : ∀ c, Module.length (N.O i) ↥(homChi N S Rel c) < ⊤) :
    N.vcc i π ≤ lenUnit (O := N.O i) (N.l i) ↥(homRho N S Rel) +
      ∑ c, lenUnit (O := N.O i) (N.l i) ↥(homChi N S Rel c) := by sorry
