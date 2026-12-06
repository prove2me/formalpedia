-- Prove2me | Theorems.hex_e4.hex_30.Thm_GlobalTheory_Mem_Col2_TC_GLev0_lev_iff
-- name    : GlobalTheory.Mem.Col2.TC.GLev0.lev_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T10:43:10.618261+00:00
-- url     : https://prove2.me/theorems/e4306789-e710-5c24-9e9f-52f34bcb18e6
-- title:
--   GLev0: lev iff
-- statement:
--   The GLev0 construction uses the lev iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevelTwistPrimesStepZeroCharacterEqOne.lean#L237-L278
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevelTwistPrimesStepZeroCharacterEqOne.lean#L237-L278

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_fc.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueEqZeroIff
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_95.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelTwistPrimesStepZeroCharacterEqOne
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.UG.P Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.LevRead Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.GLev0
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
variable {B : Base} {X : PreX B.toPre}
variable (I : TC B X)

theorem GlobalTheory.Mem.Col2.TC.GLev0.lev_iff (hI : I.Ok) {u : B.Word} {Lb : Unit → Submodule (𝓞 B.host.E) (Fin (B.R.N 0) → B.host.E)}
    {U : Unit → Subgroup (GA B (B.R.N 0))} {chi : ∀ β, U β →* ℂˣ} {y : (I.stp u I.mu0 0).Cl → GA B (B.R.N 0)}
    {st : ∀ c, (I.stp u I.mu0 0).Stab c → GL (Fin (B.R.N 0)) B.host.E} {k : Unit → GA B (B.R.N 0)}
    (hR : I.Reads u I.mu0 0 (fun _ => ()) Lb U chi y st k) (c : (I.stp u I.mu0 0).Cl) {x m : GA B (B.R.N 0)}
    (hxm : y c * x * k () = y c * k () * m⁻¹) (hm : m ∈ Formalism.L2.Herm.UstdAf B.sp.cm (B.R.N 0))
    (h1 : ∀ i j, (m : Matrix (Fin (B.R.N 0)) (Fin (B.R.N 0)) (AfE B.host.F B.host.E)) i j ∈ RInt B.host.F B.host.E)
    (h2 : ∀ i j, ((m⁻¹ : GA B (B.R.N 0)) : Matrix (Fin (B.R.N 0)) (Fin (B.R.N 0)) (AfE B.host.F B.host.E)) i j ∈
      RInt B.host.F B.host.E)
    (hT : ∀ P ∈ (B.primes X).vT u, ∀ i j, adAt B.host.F P ((m : Matrix (Fin (B.R.N 0)) (Fin (B.R.N 0)) (AfE B.host.F B.host.E)) i j) =
      adAt B.host.F P (((1 : GA B (B.R.N 0)) : Matrix (Fin (B.R.N 0)) (Fin (B.R.N 0)) (AfE B.host.F B.host.E)) i j))
    {h : GLG B.host.E (B.R.N 0) (B.primes X).vGs} (hh : ∀ w : (B.primes X).vGs, IsRed w.1 m (h w : Matrix _ _ _)) :
    x ∈ U () ↔ ∀ w, h w ∈ (colLev I.Ch 0 w).H := by sorry
