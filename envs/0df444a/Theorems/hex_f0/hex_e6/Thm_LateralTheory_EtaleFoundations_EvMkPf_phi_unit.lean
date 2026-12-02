-- Prove2me | Theorems.hex_f0.hex_e6.Thm_LateralTheory_EtaleFoundations_EvMkPf_phi_unit
-- name    : LateralTheory.EtaleFoundations.EvMkPf.phi_unit
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T16:15:30.04701+00:00
-- url     : https://prove2.me/theorems/f0e687b0-7c03-5f1e-849e-c95e5fec9246
-- title:
--   Ev Mk Pf: phi unit
-- statement:
--   The Ev Mk Pf construction uses the phi unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/PpEvMkPf.lean#L28-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/PpEvMkPf.lean#L28-L35

import Definitions.hex_84.hex_95.Def_Development_EtaleCohomology_TateTwists_EtaleSemilinearCohomologyOperationExistsOfEvalua
import Definitions.hex_51.hex_a1.Def_Development_EtaleCohomology_TateTwists_PpEvMkPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.EvMkPf
variable {R : Type} [CommRing R] {E : Spc} {I : Cx R}

theorem LateralTheory.EtaleFoundations.EvMkPf.phi_unit (k : ℕ) (s : ℤ) (F : ∀ U : Scheme.{0}, Sx E k U → Sec (I.X s) U)
    (hF : ∀ (V U : Scheme.{0}) (g : V ⟶ U) (x : Sx E k U), Sec.res g (F U x) = F V (x.res g)) :
    toSheafify Scheme.etaleTopology.{0} ((freeP R).obj (E.obj (op (SimplexCategory.mk k)))) ≫ (phi k s F hF).hom =
      eta k s F hF := by sorry
