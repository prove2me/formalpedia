-- Prove2me | Theorems.hex_de.hex_d0.Thm_GlobalTheory_HopfFitt_det_mul_mem
-- name    : GlobalTheory.HopfFitt.det_mul_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:21:07.327465+00:00
-- url     : https://prove2.me/theorems/ded0cbe4-bf35-5dc5-8dee-9e8dc4d86ba4
-- title:
--   Hopf Fitt: det mul mem
-- statement:
--   The Hopf Fitt construction uses the det mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralCartierDual.lean#L15-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralCartierDual.lean#L15-L24

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_cd.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralCartierDual
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_f4.hex_45.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HopfFitt

theorem GlobalTheory.HopfFitt.det_mul_mem {D : Type} [CommRing D] {n : ℕ} (T : Matrix (Fin n) (Fin n) D) (v : Fin n → D)
    (J : Ideal D) (h : ∀ k, T.mulVec v k ∈ J) (k : Fin n) : T.det * v k ∈ J := by sorry
