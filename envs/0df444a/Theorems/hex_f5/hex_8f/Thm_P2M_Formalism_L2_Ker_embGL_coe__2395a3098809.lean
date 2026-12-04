-- Prove2me | Theorems.hex_f5.hex_8f.Thm_P2M_Formalism_L2_Ker_embGL_coe__2395a3098809
-- name    : P2M_Formalism_L2_Ker_embGL_coe__2395a3098809
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:23:54.672417+00:00
-- url     : https://prove2.me/theorems/f58f4784-c5ea-5f25-9049-5dcc6b2f8b68
-- title:
--   P2 M Formalism L2 Ker emb GL coe  2395a3098809: P2 M Formalism L2 Ker emb GL coe  2395a3098809
-- statement:
--   The P2 M Formalism L2 Ker emb GL coe  2395a3098809 construction uses the P2 M Formalism L2 Ker emb GL coe  2395a3098809 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/InterlaceDifferenceShiftInvariant.lean#L2157-L2160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/InterlaceDifferenceShiftInvariant.lean#L2157-L2160

import Mathlib
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_9f.hex_91.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_BranchMap
import Definitions.hex_14.hex_2a.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_Numeric
import Definitions.hex_1a.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_StdDual
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_ba.hex_52.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardIntegralLatticeExists
import Definitions.hex_59.hex_62.Def_Formalism_LocalRingCardinality_FactDelDualNabla
import Definitions.hex_a8.hex_5b.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_BranchScale
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_0d.hex_22.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_WeylDim
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Definitions.hex_b1.hex_c5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Wlocal
import Definitions.hex_1b.hex_ac.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_InterlaceDifferenceShiftInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
noncomputable section
set_option linter.unusedSimpArgs false
open MvPolynomial NumberField
open scoped Matrix
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br
variable {K : Type} [Field K] {N n : ℕ} (hN : N = n + 1)

theorem P2M_Formalism_L2_Ker_embGL_coe__2395a3098809 (g : GL (Fin n) K) :
    ((Formalism.MainNotions.PrimeDegreeVariant.embGL K n N hN.symm g : GL (Fin N) K) : Matrix (Fin N) (Fin N) K) =
      (Matrix.fromBlocks (g : Matrix (Fin n) (Fin n) K) 0 0 (1 : Matrix (Fin 1) (Fin 1) K)).submatrix
        (finSumFinEquiv.trans (finCongr hN.symm)).symm (finSumFinEquiv.trans (finCongr hN.symm)).symm := by sorry

alias «Formalism».«L2».«Ker».«embGL_coe'» := P2M_Formalism_L2_Ker_embGL_coe__2395a3098809
