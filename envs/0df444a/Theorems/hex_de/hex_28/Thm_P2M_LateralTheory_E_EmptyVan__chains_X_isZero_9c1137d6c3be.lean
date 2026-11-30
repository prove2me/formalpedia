-- Prove2me | Theorems.hex_de.hex_28.Thm_P2M_LateralTheory_E_EmptyVan__chains_X_isZero_9c1137d6c3be
-- name    : P2M_LateralTheory_E_EmptyVan__chains_X_isZero_9c1137d6c3be
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:30:58.608305+00:00
-- url     : https://prove2.me/theorems/de2847c5-6e65-5375-a715-9792924f2dc3
-- title:
--   P2 M Lateral Theory E Empty Van  chains X is Zero 9c1137d6c3be: P2 M Lateral Theory E Empty Van  chains X is Zero 9c1137d6c3be
-- statement:
--   The P2 M Lateral Theory E Empty Van  chains X is Zero 9c1137d6c3be construction uses the P2 M Lateral Theory E Empty Van  chains X is Zero 9c1137d6c3be property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EmptyVan2.lean#L30-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EmptyVan2.lean#L30-L36

import Definitions.hex_8b.hex_d2.Def_Development_EtaleCohomology_EtaleSheaves_CoverPf
import Definitions.hex_4a.hex_a6.Def_Development_EtaleCohomology_EtaleSheaves_EmptyVan2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.EmptyVan₂

theorem P2M_LateralTheory_E_EmptyVan__chains_X_isZero_9c1137d6c3be {R : Type} [CommRing R] (X : Scheme.{0}) [IsEmpty X] (m : ℤ) :
    IsZero (((chains R).obj (sch.obj X)).X m) := by sorry

alias «LateralTheory».«E».«EmptyVan₂».«chains_X_isZero» := P2M_LateralTheory_E_EmptyVan__chains_X_isZero_9c1137d6c3be
