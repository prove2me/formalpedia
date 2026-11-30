-- Prove2me | Theorems.hex_f8.hex_87.Thm_GlobalTheory_CompanionTheory_Cass_hecke_pow_kills_of_proj_eq_zero
-- name    : GlobalTheory.CompanionTheory.Cass.hecke_pow_kills_of_proj_eq_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:26:31.528152+00:00
-- url     : https://prove2.me/theorems/f88733ff-db49-51a2-bec6-a449080be26a
-- title:
--   Cass: hecke pow kills of proj eq zero
-- statement:
--   The Cass construction uses the hecke pow kills of proj eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NilpotentOfProjectionZero.lean#L11-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NilpotentOfProjectionZero.lean#L11-L78

import Mathlib
import Definitions.hex_f3.hex_52.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_IsJointGenEig
import Definitions.hex_12.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CasselmanFirstPropertyStatement
import Definitions.hex_f1.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsDomMonoid
import Definitions.hex_70.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FixedVectorZeroOfDualStatement
import Definitions.hex_d9.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NilpotentOfProjectionZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep PositivityTheory.SphericalProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Cass

theorem GlobalTheory.CompanionTheory.Cass.hecke_pow_kills_of_proj_eq_zero : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (D : PositivityTheory.SphericalProduct.CassData G), ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V),
    IsSmooth π → ∀ t : D.T, D.IsStrDom t → ∀ U : Module.End ℂ (fixed π D.J),
    PositivityTheory.Lbc.IsHeckeOpG π D.J (t : G) U → ∀ v : fixed π D.J, D.proj π (v : V) = 0 →
    ∃ j : ℕ, (U ^ j) v = 0 := by sorry
