-- Prove2me | Theorems.hex_fc.hex_61.Thm_GlobalTheory_TrueGeo_FinLow_exists_mem
-- name    : GlobalTheory.TrueGeo.FinLow.exists_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T18:49:38.752653+00:00
-- url     : https://prove2.me/theorems/fc613fd8-5ef9-5f66-807c-5bc8c330afff
-- title:
--   Fin Low: exists mem
-- statement:
--   The Fin Low construction uses the exists mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GeneratedSectionsFiniteMetricBound.lean#L19-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GeneratedSectionsFiniteMetricBound.lean#L19-L26

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_e4.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBoundAffine
import Definitions.hex_d2.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeneratedSectionsFiniteMetricBound
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_7f.hex_00.Thm_GlobalTheory_ProjSpace_IsCoordFamily_exists_mem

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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Cartier GlobalTheory.ProjVar Formalism.BasicNotions GlobalTheory.TrueGeo
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.FinLow
open SmallSec
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.TrueGeo.FinLow.exists_mem {O R : Type} [CommRing O] [IsDomain O] [CommRing R] (ρ : O →+* R) (I : Ideal R)
    (h : ∀ P : Ideal R, P.IsPrime → P.comap ρ = ⊥ → ¬ I ≤ P) : ∃ a : O, a ≠ 0 ∧ ρ a ∈ I := by sorry
