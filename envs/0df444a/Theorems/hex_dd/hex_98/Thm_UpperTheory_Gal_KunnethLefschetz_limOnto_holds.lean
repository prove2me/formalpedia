-- Prove2me | Theorems.hex_dd.hex_98.Thm_UpperTheory_Gal_KunnethLefschetz_limOnto_holds
-- name    : UpperTheory.Gal.KunnethLefschetz.limOnto_holds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:46:07.989185+00:00
-- url     : https://prove2.me/theorems/dd98ccc2-c329-4d81-b58a-4665e100a1d9
-- title:
--   Kunneth Lefschetz: lim Onto holds
-- statement:
--   The Kunneth Lefschetz construction uses the lim Onto holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/KunnethLefschetz/PLimOnto.lean#L8-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/KunnethLefschetz/PLimOnto.lean#L8-L24

import Definitions.hex_ff.hex_7d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_BasisOne
import Mathlib.CategoryTheory.CofilteredSystem
import Definitions.hex_ff.hex_ce.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_PLimOnto
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.EtaleTrace UpperTheory.Gal.KunnethLefschetz
open scoped TensorProduct DirectSum

theorem UpperTheory.Gal.KunnethLefschetz.limOnto_holds :
    UpperTheory.Gal.KunnethLefschetz.LimOnto := by sorry
