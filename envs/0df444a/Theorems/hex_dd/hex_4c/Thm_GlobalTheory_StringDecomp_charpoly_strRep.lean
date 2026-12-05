-- Prove2me | Theorems.hex_dd.hex_4c.Thm_GlobalTheory_StringDecomp_charpoly_strRep
-- name    : GlobalTheory.StringDecomp.charpoly_strRep
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:25:39.625523+00:00
-- url     : https://prove2.me/theorems/dd4c0962-a744-5382-b8ba-5d048d295365
-- title:
--   String Decomp: charpoly str Rep
-- statement:
--   The String Decomp construction uses the charpoly str Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SixthDecomposition.lean#L59-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SixthDecomposition.lean#L59-L67

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_5e.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AwayRepIsoLoc
import Definitions.hex_21.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharpolyEqOfEqOnDense
import Definitions.hex_b6.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsHeckeGaloisQOfIsHeckeGalois
import Definitions.hex_48.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SixthDecomposition
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition
noncomputable section
open GlobalTheory GlobalTheory.StringDecomp
open Formalism.MainNotions.SumRepresentations.At Topology
variable {Γ : Type} [Group Γ] {K : Type} [Field K]

theorem GlobalTheory.StringDecomp.charpoly_strRep [CharZero K] {a : ℕ} (ρ : Γ →* GL (Fin a) K) (e : Γ →* Kˣ) (g : Γ) : ∀ d : ℕ,
    ((strRep ρ e d g : GL _ K) : Matrix (Fin (a * d)) (Fin (a * d)) K).charpoly =
      ∏ j ∈ Finset.range d, ((ρ g : GL _ K) : Matrix (Fin a) (Fin a) K).charpoly.scaleRoots ((e g : K) ^ j)
  := by sorry
