-- Prove2me | Theorems.hex_fb.hex_2b.Thm_ReciprocityTheory_PGsh_BX_pairing_map
-- name    : ReciprocityTheory.PGsh.BX.pairing_map
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T15:28:21.61308+00:00
-- url     : https://prove2.me/theorems/fb2be3f5-8fc0-456e-b129-81570c763faf
-- title:
--   BX: pairing map
-- statement:
--   The BX construction uses the pairing map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/IsPairingValueAddRight.lean#L207-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/IsPairingValueAddRight.lean#L207-L254

import Definitions.hex_54.hex_79.Def_ReciprocityTheory_DualLattices_SeriesState
import Definitions.hex_36.hex_a9.Def_ReciprocityTheory_DualLattices_InstAddCommMonoidFibreFst
import Definitions.hex_6d.hex_1d.Def_ReciprocityTheory_DualLattices_NsmulFstAddSnd
import Definitions.hex_30.hex_25.Def_ReciprocityTheory_DualLattices_IsPairingValueAddRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.PGsh
universe u
variable {R₀ : Type u} [CommRing R₀]
open ReciprocityTheory.PGsh.BX
variable (B : BX R₀) {R : LAlg R₀}

theorem ReciprocityTheory.PGsh.BX.pairing_map {S : LAlg R₀} (f : LHom R S) (N : ℕ) (x y : B.G R) (z : (R : Type u)ˣ)
    (h : B.IsPairing N x y z) :
    B.IsPairing N (B.map f x) (B.map f y) (Units.map (f.1 : R →* S) z) := by sorry
