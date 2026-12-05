-- Prove2me | Theorems.hex_e0.hex_c3.Thm_GlobalTheory_CompanionTheory_FlatThick_flat_of_surjective_ker
-- name    : GlobalTheory.CompanionTheory.FlatThick.flat_of_surjective_ker
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T23:46:16.186365+00:00
-- url     : https://prove2.me/theorems/e0c3e9f6-1bb6-5c24-ae7d-37f4df2fce9a
-- title:
--   Flat Thick: flat of surjective ker
-- statement:
--   The Flat Thick construction uses the flat of surjective ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FlatThickeningQuotient.lean#L36-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FlatThickeningQuotient.lean#L36-L57

import Mathlib
import Definitions.hex_69.hex_35.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_RedMk
import Definitions.hex_35.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatThickeningQuotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.LsQ
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FlatThick

theorem GlobalTheory.CompanionTheory.FlatThick.flat_of_surjective_ker {A A' B : Type} [CommRing A] [CommRing A'] [CommRing B] (f : A →+* B) (hf : f.Flat)
    (π : A →+* A') (hπ : Function.Surjective π) (a : A) (hker : RingHom.ker π = Ideal.span {a})
    (g : A' →+* B ⧸ Ideal.span {f a}) (hg : ∀ r, g (π r) = Ideal.Quotient.mk _ (f r)) : g.Flat := by sorry
