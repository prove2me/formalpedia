-- Prove2me | Theorems.hex_f4.hex_32.Thm_Formalism_IndefR_CxPass_BlockMetrics_block_preserves_stable_subspace
-- name    : Formalism.IndefR.CxPass.BlockMetrics.block_preserves_stable_subspace
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T11:41:24.037262+00:00
-- url     : https://prove2.me/theorems/f432d161-27cc-5e1f-8b02-27d334f95758
-- title:
--   Block Metrics: block preserves stable subspace
-- statement:
--   The Block Metrics construction uses the block preserves stable subspace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxPassMet.lean#L404-L417
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxPassMet.lean#L404-L417

import Mathlib
import Definitions.hex_15.hex_fc.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSk
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_50.hex_4e.Def_Formalism_BranchSandwichDivisors_StatementL
import Definitions.hex_ae.hex_e3.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassMet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass Formalism.IndefR.CxPass.BlockMetrics
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}

theorem Formalism.IndefR.CxPass.BlockMetrics.block_preserves_stable_subspace (B : BlockDat K G Pl0) (ℓ ℓ' : Lvl K G) (Z : Submodule K B.S.Forms)
    (hZ : ∀ g, Z ≤ Z.comap (B.r g)) (T : Matrix (Fin (B.nV ℓ')) (Fin (B.nV ℓ)) K) (a : MonoidAlgebra K G)
    (hT : B.vE ℓ' * T = B.S.gaMat B.r a * B.vE ℓ) {u : Fin (B.nV ℓ) → K} (hu : u ∈ B.Z0 ℓ Z) :
    T *ᵥ u ∈ B.Z0 ℓ' Z := by sorry
