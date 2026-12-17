-- Prove2me | Theorems.hex_dd.hex_49.Thm_GlobalTheory_FlagAmple_PlkLoc_LowerTri_eq_lower_mul_of_plk_prop
-- name    : GlobalTheory.FlagAmple.PlkLoc.LowerTri.eq_lower_mul_of_plk_prop
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:56:46.433612+00:00
-- url     : https://prove2.me/theorems/dd496188-4a08-59e6-ba86-80e190eff1d5
-- title:
--   Lower Tri: eq lower mul of plk prop
-- statement:
--   The Lower Tri construction uses the eq lower mul of plk prop property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PluckerMatricesLowerTriangular.lean#L76-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PluckerMatricesLowerTriangular.lean#L76-L87

import Mathlib
import Definitions.hex_e7.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemNonzeroLocusSecOfRat
import Definitions.hex_07.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PluckerNonzeroIffIndependent
import Definitions.hex_36.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCoordNeZero
import Definitions.hex_59.hex_01.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DualGramInterpGram
import Definitions.hex_7d.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PluckerMatricesLowerTriangular
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagAmple GlobalTheory.FlagAmple.PlkLoc GlobalTheory.FlagAmple.PlkLoc.LowerTri
open GlobalTheory.FlagEmb

theorem GlobalTheory.FlagAmple.PlkLoc.LowerTri.eq_lower_mul_of_plk_prop : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (K : Type) [Field K] (M M' : GlobalTheory.FlagBundle.Mat S.Dw.mult K), (∀ τ, IsUnit (M τ).det) → (∀ τ, IsUnit (M' τ).det) → (∀ x : GlobalTheory.FlagAmple.Step S.Dw, ∃ u : Kˣ, GlobalTheory.FlagAmple.PlkLoc.plkFn M x = (u : K) • GlobalTheory.FlagAmple.PlkLoc.plkFn M' x) → ∀ τ, ∃ L : Matrix (Fin (S.Dw.mult τ)) (Fin (S.Dw.mult τ)) K, M τ = L * M' τ ∧ ∀ i l, i < l → L i l = 0 := by sorry
