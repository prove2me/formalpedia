-- Prove2me | Theorems.hex_fe.hex_d2.Thm_KKPSpectral_P2M_BN_adjacencyEigenvalues__antitone_d437ce07cc5f
-- name    : KKPSpectral.P2M_BN_adjacencyEigenvalues__antitone_d437ce07cc5f
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T02:46:17.795152+00:00
-- url     : https://prove2.me/theorems/fed26092-14f7-5ae2-8a74-5906bca85d3f
-- title:
--   KKPSpectral: P2 M BN adjacency Eigenvalues  antitone d437ce07cc5f
-- statement:
--   The KKPSpectral construction uses the P2 M BN adjacency Eigenvalues  antitone d437ce07cc5f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Definition.lean#L37-L40
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Definition.lean#L37-L40

module
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Definitions.hex_3c.hex_73.Def_KKPSpectral_BN_Definition
set_option autoImplicit true
@[expose] public section
public section
open BN
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem KKPSpectral.P2M_BN_adjacencyEigenvalues__antitone_d437ce07cc5f
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Antitone (adjacencyEigenvalues₀ G) := by sorry

alias «BN».«adjacencyEigenvalues₀_antitone» := KKPSpectral.P2M_BN_adjacencyEigenvalues__antitone_d437ce07cc5f
