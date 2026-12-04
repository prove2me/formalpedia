-- Prove2me | Theorems.hex_fe.hex_cb.Thm_GlobalTheory_GaloisPoints_exists_sigma_iso
-- name    : GlobalTheory.GaloisPoints.exists_sigma_iso
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:44:51.169015+00:00
-- url     : https://prove2.me/theorems/fecbee86-4549-5cf0-9f99-b4b6244193af
-- title:
--   Galois Points: exists sigma iso
-- statement:
--   The Galois Points construction uses the exists sigma iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsHomOfEquivariant.lean#L39-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsHomOfEquivariant.lean#L39-L59

import Mathlib
import Definitions.hex_e0.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AllTorsMap
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_95.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHomOfEquivariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.FlatTors GlobalTheory.IndefiniteRowSideFullHecke.FlatIsoUnitGenerator
open scoped TensorProduct
open GlobalTheory GlobalTheory.GaloisPoints

theorem GlobalTheory.GaloisPoints.exists_sigma_iso {K : Type} [Field K] (X : Over (Sp K)) [IsFinite X.hom] [Etale X.hom] :
    ∃ (I : Type) (L : I → Type) (_ : ∀ i, Field (L i)) (_ : ∀ i, Algebra K (L i))
      (e : (∐ fun i => Sp (L i)) ≅ X.left), (∀ i, Algebra.IsAlgebraic K (L i)) ∧
      ∀ i, Sigma.ι (fun i => Sp (L i)) i ≫ e.hom ≫ X.hom = spMap (algebraMap K (L i)) := by sorry
