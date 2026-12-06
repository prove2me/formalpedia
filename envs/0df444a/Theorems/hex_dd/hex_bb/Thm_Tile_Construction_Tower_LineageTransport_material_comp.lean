-- Prove2me | Theorems.hex_dd.hex_bb.Thm_Tile_Construction_Tower_LineageTransport_material_comp
-- name    : Tile.Construction.Tower.LineageTransport.material_comp
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T13:59:48.080075+00:00
-- url     : https://prove2.me/theorems/ddbbe91a-4226-5d9b-a0e9-1a012b5d3983
-- title:
--   Lemma material_comp (Tower.LineageTransport)
-- statement:
--   Auxiliary lemma `Tile.Construction.Tower.LineageTransport.material_comp` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Tower.LineageTransport`). The formal statement is the source declaration verbatim. A definition of the construction uses this lemma, so it is published as a node and the definition imports it.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Tower/LineageTransport.lean#L791

import Definitions.hex_f0.hex_ac.Def_Tile_Construction_Passes_Cbp_Adm0
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Tower.LineageTransport

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Prefix.DecoderWitness

universe u

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

open Tile.Construction.Prefix.Source.SourceTransport

section RecordTransport

variable {first middle last : (simulator code hcode hseed).State}
  {before : SourceHistory code hcode hseed first}
  {intermediate : SourceHistory code hcode hseed middle}
  {after : SourceHistory code hcode hseed last}
  {rawA : RawSkeleton before} {rawB : RawSkeleton intermediate} {rawC : RawSkeleton after}
  {ancestryA : AuthenticatedAncestry rawA} {ancestryB : AuthenticatedAncestry rawB}
  {ancestryC : AuthenticatedAncestry rawC}
  {a : before.NonseedOccurrence} {b : intermediate.NonseedOccurrence}
  {c : after.NonseedOccurrence} {ownerA ownerB ownerC : Position 2}

theorem material_comp {targetA targetB targetC : SourceMaterial.Stage code}
    {oldMaterial : SourceMaterial.EntryMaterial ancestryA a targetA}
    {midMaterial : SourceMaterial.EntryMaterial ancestryB b targetB}
    {newMaterial : SourceMaterial.EntryMaterial ancestryC c targetC}
    (f g : Nat → Nat)
    (occA : before.NonseedOccurrence → intermediate.NonseedOccurrence)
    (occB : intermediate.NonseedOccurrence → after.NonseedOccurrence)
    (leading : CertificateTransport.Material f occA oldMaterial midMaterial)
    (trailing : CertificateTransport.Material g occB midMaterial newMaterial) :
    CertificateTransport.Material (g ∘ f) (occB ∘ occA) oldMaterial newMaterial := by sorry

end RecordTransport

end

end LineageTransport

end Tower

end Construction

end Tile
