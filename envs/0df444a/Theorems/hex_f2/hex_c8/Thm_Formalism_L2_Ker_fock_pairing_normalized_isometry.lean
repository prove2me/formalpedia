-- Prove2me | Theorems.hex_f2.hex_c8.Thm_Formalism_L2_Ker_fock_pairing_normalized_isometry
-- name    : Formalism.L2.Ker.fock_pairing_normalized_isometry
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:17:47.551703+00:00
-- url     : https://prove2.me/theorems/f2c8a207-bfbc-5018-b298-53c519bfa733
-- title:
--   Ker: fock pairing normalized isometry
-- statement:
--   The Ker construction uses the fock pairing normalized isometry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LowerTieChain.lean#L19-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LowerTieChain.lean#L19-L43

import Mathlib
import Definitions.hex_1b.hex_ac.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_InterlaceDifferenceShiftInvariant
import Definitions.hex_39.hex_e7.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_TensorFockHolds
import Definitions.hex_dc.hex_59.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LowerTieChain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br Formalism.GradedWeylDivisibility Formalism.REAL
open Formalism.BranchingDeterminantCap
variable {N n : ℕ} (hN : N = n + 1) (l : DomWeight N) (s : DomWeight n)

theorem Formalism.L2.Ker.fock_pairing_normalized_isometry (c : Fin n → ℕ) (p q : MvPolynomial (Fin n × Fin n) ℂ) (hp : p ∈ nablaSq ℂ n s)
    (hq : q ∈ nablaSq ℂ n s) :
    fockF (nmJ hN l c p) (nmJ hN l c q) * fockF (extremal ℂ n s) (extremal ℂ n s) =
      fockF (nmJ hN l c (extremal ℂ n s)) (nmJ hN l c (extremal ℂ n s)) * fockF p q := by sorry
