-- Prove2me | Theorems.hex_de.hex_6c.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_proj_sup
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.proj_sup
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:43:03.626262+00:00
-- url     : https://prove2.me/theorems/de6ccaf4-4ec0-5312-866b-c5ef1fded16c
-- title:
--   Standard Monomial Space: proj sup
-- statement:
--   The Standard Monomial Space construction uses the proj sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L2339-L2363
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L2339-L2363

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G
open Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.CovariantDegrees

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.proj_sup {Kf : Type} [Field Kf] {N r K : ℕ} (LL : Letters (Fin N))
    (hJ1 : ∀ (b' b'' : Fin N → ℕ) (P1 : PPath r N LL b') (P2 : PPath K N LL b''),
      jointType Kf LL P1.mu P2.mu ≤ biPol Kf b' b'')
    (Q Q' : Set ((Fin (N + 1) → Fin r → ℤ) × (Fin (N + 1) → Fin K → ℤ))) (hQ : ∀ q ∈ Q, proj_HasPaths LL q)
    (c' c'' : Fin N → ℕ)
    (hQQ : ∀ (P1 : PPath r N LL c') (P2 : PPath K N LL c''), (P1.mu, P2.mu) ∈ Q → (P1.mu, P2.mu) ∈ Q')
    (x : MvPolynomial (Fin N × Fin (r + K)) Kf) (hx : x ∈ ⨆ q ∈ Q, jointType Kf LL q.1 q.2) :
    suppProj Kf (biSet c' c'') x ∈ ⨆ q ∈ Q', jointType Kf LL q.1 q.2 := by sorry
