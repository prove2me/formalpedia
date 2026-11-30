-- Prove2me | Theorems.hex_ef.hex_e3.Thm_LateralTheory_CohomologicalPurity_Cl_DiscPf_etale_discrete_chains_degree_zero_iso_free_naturality
-- name    : LateralTheory.CohomologicalPurity.Cl.DiscPf.etale_discrete_chains_degree_zero_iso_free_naturality
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:52:32.06614+00:00
-- url     : https://prove2.me/theorems/efe38057-2528-5884-9749-99f0ed7e3802
-- title:
--   Disc Pf: etale discrete chains degree zero iso free naturality
-- statement:
--   The Disc Pf construction uses the etale discrete chains degree zero iso free naturality property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDiscPf.lean#L85-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDiscPf.lean#L85-L90

import Definitions.hex_a6.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafClCut
import Definitions.hex_0a.hex_48.Def_Development_EtaleCohomology_KummerTheory_DictNormalPf
import Definitions.hex_f1.hex_7a.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDiscPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl LateralTheory.CohomologicalPurity.Cl.DiscPf
variable {R : Type} [CommRing R]

theorem LateralTheory.CohomologicalPurity.Cl.DiscPf.etale_discrete_chains_degree_zero_iso_free_naturality (P' P : PSh) (f : P' ⟶ P) :
    ((chains R).map (disc.map f)).f (-((0 : ℕ) : ℤ)) ≫ (e0 R P).hom = (e0 R P').hom ≫ (free R).map f := by sorry
