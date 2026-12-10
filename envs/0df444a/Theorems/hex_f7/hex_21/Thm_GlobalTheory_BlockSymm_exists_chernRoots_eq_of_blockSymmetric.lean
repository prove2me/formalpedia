-- Prove2me | Theorems.hex_f7.hex_21.Thm_GlobalTheory_BlockSymm_exists_chernRoots_eq_of_blockSymmetric
-- name    : GlobalTheory.BlockSymm.exists_chernRoots_eq_of_blockSymmetric
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T17:34:20.457193+00:00
-- url     : https://prove2.me/theorems/f72126b5-90bc-5970-9d85-cd0f0e8b708d
-- title:
--   Block Symm: exists chern Roots eq of block Symmetric
-- statement:
--   The Block Symm construction uses the exists chern Roots eq of block Symmetric property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SymmetricPolyChernRoots.lean#L157-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SymmetricPolyChernRoots.lean#L157-L163

import Mathlib
import Definitions.hex_5a.hex_af.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordProportionality_1c657ce3df292e7e
import Definitions.hex_c2.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_SigmaSplitSymmInl
import Definitions.hex_fc.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SymmetricPolyChernRoots
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_Chow_IsBlockHomogeneous_rename

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BlockSymm

theorem GlobalTheory.BlockSymm.exists_chernRoots_eq_of_blockSymmetric : ∀ (ι : Type) [Fintype ι] (m : ι → ℕ) (S : MvPolynomial (Root m) ℝ),
    (∀ w : ∀ τ, Equiv.Perm (Fin (m τ)), rename (Equiv.sigmaCongrRight w) S = S) →
    ∃ R : MvPolynomial (ι × ℕ) ℝ, chernRoots m R = S := by sorry
