-- Prove2me | Theorems.hex_ec.hex_ac.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_sf_two
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.sf_two
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:21:18.662758+00:00
-- url     : https://prove2.me/theorems/ecaced9d-ed20-5611-bef1-af9e56715dee
-- title:
--   Local Lattice Bases: sf two
-- statement:
--   The Local Lattice Bases construction uses the sf two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PKerAtP.lean#L252-L311
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PKerAtP.lean#L252-L311

import Definitions.hex_33.hex_86.Def_Formalism_LocalToGlobal_UnitaryNorms_UnramT
import Definitions.hex_13.hex_98.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PDnDil
import Definitions.hex_6e.hex_99.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLcInt
import Definitions.hex_81.hex_c8.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRLocW
import Definitions.hex_49.hex_7e.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrames
import Definitions.hex_0f.hex_f0.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PKerAtP
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Ideal IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.L2.Forms
open Matrix Formalism.UG IsDedekindDomain
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
set_option maxHeartbeats 2000000

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.sf_two {n : ℕ} (v : HeightOneSpectrum (𝓞 F)) (L1 L2 Lb : Submodule (𝓞 E) (Fin n → E))
    {Mm : Type} [AddCommGroup Mm] [Module (intV E v) Mm]
    (f : latS (F := F) (v.adicCompletion F) (intV E v) Lb →ₗ[intV E v] Mm)
    (y1 y2 : GL (Fin n) (E ⊗[F] v.adicCompletion F))
    (hy1 : ∀ x, x ∈ latS (F := F) (v.adicCompletion F) (intV E v) L1 ↔
      ((y1⁻¹ : GL (Fin n) _) : Matrix (Fin n) (Fin n) _) *ᵥ x ∈ latS (F := F) (v.adicCompletion F) (intV E v) Lb)
    (hy2 : ∀ x, x ∈ latS (F := F) (v.adicCompletion F) (intV E v) L2 ↔
      ((y2⁻¹ : GL (Fin n) _) : Matrix (Fin n) (Fin n) _) *ᵥ x ∈ latS (F := F) (v.adicCompletion F) (intV E v) Lb)
    (Γ : Matrix (Fin n) (Fin n) E) (g : GL (Fin n) (E ⊗[F] v.adicCompletion F))
    (hgM : (g : Matrix (Fin n) (Fin n) _) = ((y1⁻¹ : GL (Fin n) _) : Matrix (Fin n) (Fin n) _) *
      Γ.map (inclE (F := F) (v.adicCompletion F)) * (y2 : Matrix (Fin n) (Fin n) _))
    (hg : g ∈ stabGL (latS (F := F) (v.adicCompletion F) (intV E v) Lb))
    (hF : ∀ z ∈ L2, ∃ a : 𝓞 F, a ∉ v.asIdeal ∧ (algebraMap (𝓞 F) (𝓞 E) a) • (Γ *ᵥ z) ∈ L1 ∧
      ∀ (h1 : ((y1⁻¹ : GL (Fin n) _) : Matrix (Fin n) (Fin n) _) *ᵥ
          (fun k => inclE (F := F) (v.adicCompletion F) (((algebraMap (𝓞 F) (𝓞 E) a) • (Γ *ᵥ z)) k)) ∈
          latS (F := F) (v.adicCompletion F) (intV E v) Lb)
        (h2 : ((y2⁻¹ : GL (Fin n) _) : Matrix (Fin n) (Fin n) _) *ᵥ
          (fun k => inclE (F := F) (v.adicCompletion F) (((algebraMap (𝓞 F) (𝓞 E) a) • z) k)) ∈
          latS (F := F) (v.adicCompletion F) (intV E v) Lb),
        f ⟨_, h1⟩ = f ⟨_, h2⟩) :
    g ∈ stabFun (latS (F := F) (v.adicCompletion F) (intV E v) Lb) f := by sorry
