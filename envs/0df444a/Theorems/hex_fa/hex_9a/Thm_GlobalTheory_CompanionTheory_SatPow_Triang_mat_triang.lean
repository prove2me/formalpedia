-- Prove2me | Theorems.hex_fa.hex_9a.Thm_GlobalTheory_CompanionTheory_SatPow_Triang_mat_triang
-- name    : GlobalTheory.CompanionTheory.SatPow.Triang.mat_triang
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:18:03.405438+00:00
-- url     : https://prove2.me/theorems/fa9af898-f50e-510e-a3e6-9bbaf30f96a4
-- title:
--   Triang: mat triang
-- statement:
--   The Triang construction uses the mat triang property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BruhatWeightDecreases.lean#L319-L349
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BruhatWeightDecreases.lean#L319-L349

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_c5.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsStrictDom
import Definitions.hex_55.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPermWOne
import Definitions.hex_42.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemIwUIff
import Definitions.hex_9a.hex_d9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IwahoriEntryBound
import Definitions.hex_3c.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BruhatWeightDecreases
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.SatPow
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatPow GlobalTheory.CompanionTheory.SatPow.Triang
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}

theorem GlobalTheory.CompanionTheory.SatPow.Triang.mat_triang {R I B T : Matrix (Fin n) (Fin n) L} {π π' : Equiv.Perm (Fin n)}
    (hR : IwEnt R) (hRd : ∀ i, Valued.v (R i i) = 1) (hI : IwEnt I) (hId : ∀ i, Valued.v (I i i) = 1)
    (hBz : ∀ a, B a a ≠ 0) (hTz : ∀ a, T a a ≠ 0)
    (hdom : ∀ i j, i < j → ordL (T j j) < ordL (T i i))
    (hB : ∀ i j, j < i → B i j = 0)
    (hg : ∀ a c, R (π a) c * T c c = ∑ x, B a x * I (π' x) c) :
    ∑ a : Fin n, ((a.val : ℤ) + 1) * ordL (T (π' a) (π' a)) <
        ∑ a : Fin n, ((a.val : ℤ) + 1) * ordL (T (π a) (π a)) ∨
      (π' = π ∧ ∀ a, ordL (B a a) = ordL (T (π a) (π a))) := by sorry
