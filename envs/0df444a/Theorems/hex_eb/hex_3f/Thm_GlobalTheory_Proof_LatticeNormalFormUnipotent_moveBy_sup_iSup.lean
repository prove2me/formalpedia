-- Prove2me | Theorems.hex_eb.hex_3f.Thm_GlobalTheory_Proof_LatticeNormalFormUnipotent_moveBy_sup_iSup
-- name    : GlobalTheory.Proof.LatticeNormalFormUnipotent.moveBy_sup_iSup
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T11:48:00.48216+00:00
-- url     : https://prove2.me/theorems/eb3f0ff3-928a-5564-a819-7bcd2396f812
-- title:
--   Lattice Normal Form Unipotent: move By sup i Sup
-- statement:
--   The Lattice Normal Form Unipotent construction uses the move By sup i Sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LatticeNormalFormUnipotent.lean#L223-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LatticeNormalFormUnipotent.lean#L223-L227

import Mathlib
import Definitions.hex_90.hex_5a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LatticeNormalFormUnipotent
import Definitions.hex_4e.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatticeNormalFormUnipotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.LatticeNormalFormUnipotent
open GlobalTheory.IndefiniteRowSideFullHecke.FlagUnipotentSemidirect Module
variable {O F Y : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field F] [Algebra O F]
  [IsFractionRing O F] [AddCommGroup Y] [Module F Y] [Module O Y] [IsScalarTower O F Y] {c : ℕ}
omit [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]

theorem GlobalTheory.Proof.LatticeNormalFormUnipotent.moveBy_sup_iSup (g : Y ≃ₗ[F] Y) (M : Submodule O Y) (v : Fin c → Y) :
    moveBy g (M ⊔ ⨆ i, Submodule.span O {v i}) = moveBy g M ⊔ ⨆ i, Submodule.span O {g (v i)} := by sorry
