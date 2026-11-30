-- Prove2me | Theorems.hex_e4.hex_e1.Thm_Formalism_MainNotions_SelectionLemmas_Pf_lam_map_phc
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.lam_map_phc
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:44:30.650373+00:00
-- url     : https://prove2.me/theorems/e4e16c97-d9fa-53d8-9a0e-8ef4ae7b064f
-- title:
--   Pf: lam map phc
-- statement:
--   The Pf construction uses the lam map phc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/RestLamOfRests.lean#L53-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/RestLamOfRests.lean#L53-L61

import Definitions.hex_2b.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_LamProdMonomial
import Definitions.hex_56.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_RestCountOf
import Definitions.hex_2e.hex_45.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_FiniteRestrictSupport
import Definitions.hex_e4.hex_97.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_RestLamOfRests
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
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace

theorem Formalism.MainNotions.SelectionLemmas.Pf.lam_map_phc {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {n' r : ℕ} [NeZero n'] (X : Dat n' r)
    (p K : ℕ) (j : Fin X.F.J) (P : SegRing R r K) :
    MvPolynomial.map f (X.phc p K R (j.val : ℤ) P) = lam_ph (X.lamG K) (X.lamE p K) j (MvPolynomial.map f P) := by sorry
