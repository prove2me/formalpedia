-- Prove2me | Theorems.hex_de.hex_a3.Thm_GlobalTheory_LatChain_Principal_lc_map
-- name    : GlobalTheory.LatChain.Principal.lc_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:11:13.354778+00:00
-- url     : https://prove2.me/theorems/dea395b6-00c2-5c26-9ca0-6d916793df37
-- title:
--   Principal: lc map
-- statement:
--   The Principal construction uses the lc map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoverRegularisingFunctions.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoverRegularisingFunctions.lean#L21-L24

import Mathlib
import Definitions.hex_aa.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriModOfBlockTriangular
import Definitions.hex_7c.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlowupEffectiveCartierCoverStatement
import Definitions.hex_c7.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverMorphismGenericPointSpecializesStatement
import Definitions.hex_32.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIdealSheafAwayFromP
import Definitions.hex_e1.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoverRegularisingFunctions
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
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.TrivFlag GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.TrueCx GlobalTheory.ConstLat GlobalTheory.LatChain Filter Topology
open scoped Classical
open GlobalTheory GlobalTheory.LatChain GlobalTheory.LatChain.Principal
variable {K K' : Type} [Field K] [Field K'] {R : Subring K} {R' : Subring K'} {σ τ : Type} [Fintype σ] [Fintype τ]

theorem GlobalTheory.LatChain.Principal.lc_map (φ : K →+* K') (hφ : ∀ a ∈ R, φ a ∈ R') {g : σ → K} {a : K} (h : Lc R g a) :
    Lc R' (fun s => φ (g s)) (φ a) := by sorry
