-- Prove2me | Theorems.hex_e7.hex_b7.Thm_P2M_GlobalTheory_CompanionTheory_BlockEntry_infEmb_compInf_sInf__4afa6a9706f2
-- name    : P2M_GlobalTheory_CompanionTheory_BlockEntry_infEmb_compInf_sInf__4afa6a9706f2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:19:05.994365+00:00
-- url     : https://prove2.me/theorems/e7b7f0b2-0377-501c-8b5d-78d72f16b9b3
-- title:
--   P2 M Global Theory Companion Theory Block Entry inf Emb comp Inf s Inf  4afa6a9706f2: P2 M Global Theory Companion Theory Block Entry inf Emb comp Inf s Inf  4afa6a9706f2
-- statement:
--   The P2 M Global Theory Companion Theory Block Entry inf Emb comp Inf s Inf  4afa6a9706f2 construction uses the P2 M Global Theory Companion Theory Block Entry inf Emb comp Inf s Inf  4afa6a9706f2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ArchMatBlockEmbInfGL.lean#L76-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ArchMatBlockEmbInfGL.lean#L76-L126

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_a2.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockEmb
import Definitions.hex_02.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionTranslateAtRealPlace
import Definitions.hex_44.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LeviBlockCentreFinite_d841507d59ef167d
import Definitions.hex_33.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFiniteIdem
import Definitions.hex_80.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpGLiAddSmul
import Definitions.hex_35.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockEmbeddingArchimedeanComponents
import Definitions.hex_6d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixMulVecBasis
import Definitions.hex_d8.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DetALeviTorus_8fac101de53ce0a1
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_c8.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ArchMatBlockEmbInfGL
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.LeviHC
open Formalism.UG (cT)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BlockEntry

theorem P2M_GlobalTheory_CompanionTheory_BlockEntry_infEmb_compInf_sInf__4afa6a9706f2 : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [IsTotallyComplex E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (Φ : AF F ⊗[F] E ≃+* AdeleRing (𝓞 E) E) (j : Ainf F ⊗[F] E ≃+* InfiniteAdeleRing E), Continuous Φ → Continuous Φ.symm → (∀ x : E, j ((1 : Ainf F) ⊗ₜ[F] x) = algebraMap E (InfiniteAdeleRing E) x) → (∀ z, Φ z = (j (GlobalTheory.LFun.infTens F E z), GlobalTheory.LFun.finAdEquiv F E (GlobalTheory.LFun.finTens F E z))) → ∀ (w : InfinitePlace F) (τ : EmbOver E w) (z : GlobalTheory.CuspRep.Cinf E),
 infEmb τ (compInf F E w (Φ.symm (GlobalTheory.CuspRep.sInf E z))) = GlobalTheory.CuspRep.coord τ.1 z := by sorry

alias «GlobalTheory».«CompanionTheory».«BlockEntry».«infEmb_compInf_sInf'» := P2M_GlobalTheory_CompanionTheory_BlockEntry_infEmb_compInf_sInf__4afa6a9706f2
