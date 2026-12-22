import QMA1D.ResponseChunkedActionPrefix
import QMA1D.ActionGroups.Group01
import QMA1D.ActionGroups.Group02
import QMA1D.ActionGroups.Group03
import QMA1D.ActionGroups.Group04
import QMA1D.ActionGroups.Group05
import QMA1D.ActionGroups.Group06
import QMA1D.ActionGroups.Group07
import QMA1D.ActionGroups.Group08
import QMA1D.ActionGroups.Group09
import QMA1D.ActionGroups.Group10
import QMA1D.ActionGroups.Group11
import QMA1D.ActionGroups.Group12
import QMA1D.ActionGroups.Group13
import QMA1D.ActionGroups.Group14
import QMA1D.ActionGroups.Group15
import QMA1D.ActionGroups.Group16
import QMA1D.ActionGroups.Group17
import QMA1D.ActionGroups.Group18
import QMA1D.ActionGroups.Group19
import QMA1D.ActionGroups.Group20
import QMA1D.ActionGroups.Group21
import QMA1D.ActionGroups.Group22
import QMA1D.ActionGroups.Group23
import QMA1D.ActionGroups.Group24
import QMA1D.ActionGroups.Group25
import QMA1D.ActionGroups.Group26
import QMA1D.ActionGroups.Group27
import QMA1D.ActionGroups.Group28
import QMA1D.ActionGroups.Group29
import QMA1D.ActionGroups.Group30
import QMA1D.ActionGroups.Group31
import QMA1D.ResponseBlockCoverage

/-! All physical chunks of the supplied response stencil have checked output words. -/

namespace QMA1D

private theorem responseActionChunkTable_upTo32 (b : Fin 1024) (hb : b.val < 32) :
    responseActionChunkMatches responseActionChunkTable b :=
  responseActionChunkTable_prefix ⟨b.val, hb⟩

private theorem responseActionChunkTable_upTo64 : ∀ b : Fin 1024, b.val < 64 → responseActionChunkMatches responseActionChunkTable b :=
  responseCoveredPrefix_extend (start := 32) (length := 32)
    (responseActionChunkMatches responseActionChunkTable) (by decide) responseActionChunkTable_upTo32 responseActionChunkTable_group_01

private theorem responseActionChunkTable_upTo96 : ∀ b : Fin 1024, b.val < 96 → responseActionChunkMatches responseActionChunkTable b :=
  responseCoveredPrefix_extend (start := 64) (length := 32)
    (responseActionChunkMatches responseActionChunkTable) (by decide) responseActionChunkTable_upTo64 responseActionChunkTable_group_02

private theorem responseActionChunkTable_upTo128 : ∀ b : Fin 1024, b.val < 128 → responseActionChunkMatches responseActionChunkTable b :=
  responseCoveredPrefix_extend (start := 96) (length := 32)
    (responseActionChunkMatches responseActionChunkTable) (by decide) responseActionChunkTable_upTo96 responseActionChunkTable_group_03

private theorem responseActionChunkTable_upTo160 : ∀ b : Fin 1024, b.val < 160 → responseActionChunkMatches responseActionChunkTable b :=
  responseCoveredPrefix_extend (start := 128) (length := 32)
    (responseActionChunkMatches responseActionChunkTable) (by decide) responseActionChunkTable_upTo128 responseActionChunkTable_group_04

private theorem responseActionChunkTable_upTo192 : ∀ b : Fin 1024, b.val < 192 → responseActionChunkMatches responseActionChunkTable b :=
  responseCoveredPrefix_extend (start := 160) (length := 32)
    (responseActionChunkMatches responseActionChunkTable) (by decide) responseActionChunkTable_upTo160 responseActionChunkTable_group_05

private theorem responseActionChunkTable_upTo224 : ∀ b : Fin 1024, b.val < 224 → responseActionChunkMatches responseActionChunkTable b :=
  responseCoveredPrefix_extend (start := 192) (length := 32)
    (responseActionChunkMatches responseActionChunkTable) (by decide) responseActionChunkTable_upTo192 responseActionChunkTable_group_06

private theorem responseActionChunkTable_upTo256 : ∀ b : Fin 1024, b.val < 256 → responseActionChunkMatches responseActionChunkTable b :=
  responseCoveredPrefix_extend (start := 224) (length := 32)
    (responseActionChunkMatches responseActionChunkTable) (by decide) responseActionChunkTable_upTo224 responseActionChunkTable_group_07

private theorem responseActionChunkTable_upTo288 : ∀ b : Fin 1024, b.val < 288 → responseActionChunkMatches responseActionChunkTable b :=
  responseCoveredPrefix_extend (start := 256) (length := 32)
    (responseActionChunkMatches responseActionChunkTable) (by decide) responseActionChunkTable_upTo256 responseActionChunkTable_group_08

private theorem responseActionChunkTable_upTo320 : ∀ b : Fin 1024, b.val < 320 → responseActionChunkMatches responseActionChunkTable b :=
  responseCoveredPrefix_extend (start := 288) (length := 32)
    (responseActionChunkMatches responseActionChunkTable) (by decide) responseActionChunkTable_upTo288 responseActionChunkTable_group_09

private theorem responseActionChunkTable_upTo352 : ∀ b : Fin 1024, b.val < 352 → responseActionChunkMatches responseActionChunkTable b :=
  responseCoveredPrefix_extend (start := 320) (length := 32)
    (responseActionChunkMatches responseActionChunkTable) (by decide) responseActionChunkTable_upTo320 responseActionChunkTable_group_10

private theorem responseActionChunkTable_upTo384 : ∀ b : Fin 1024, b.val < 384 → responseActionChunkMatches responseActionChunkTable b :=
  responseCoveredPrefix_extend (start := 352) (length := 32)
    (responseActionChunkMatches responseActionChunkTable) (by decide) responseActionChunkTable_upTo352 responseActionChunkTable_group_11

private theorem responseActionChunkTable_upTo416 : ∀ b : Fin 1024, b.val < 416 → responseActionChunkMatches responseActionChunkTable b :=
  responseCoveredPrefix_extend (start := 384) (length := 32)
    (responseActionChunkMatches responseActionChunkTable) (by decide) responseActionChunkTable_upTo384 responseActionChunkTable_group_12

private theorem responseActionChunkTable_upTo448 : ∀ b : Fin 1024, b.val < 448 → responseActionChunkMatches responseActionChunkTable b :=
  responseCoveredPrefix_extend (start := 416) (length := 32)
    (responseActionChunkMatches responseActionChunkTable) (by decide) responseActionChunkTable_upTo416 responseActionChunkTable_group_13

private theorem responseActionChunkTable_upTo480 : ∀ b : Fin 1024, b.val < 480 → responseActionChunkMatches responseActionChunkTable b :=
  responseCoveredPrefix_extend (start := 448) (length := 32)
    (responseActionChunkMatches responseActionChunkTable) (by decide) responseActionChunkTable_upTo448 responseActionChunkTable_group_14

private theorem responseActionChunkTable_upTo512 : ∀ b : Fin 1024, b.val < 512 → responseActionChunkMatches responseActionChunkTable b :=
  responseCoveredPrefix_extend (start := 480) (length := 32)
    (responseActionChunkMatches responseActionChunkTable) (by decide) responseActionChunkTable_upTo480 responseActionChunkTable_group_15

private theorem responseActionChunkTable_upTo544 : ∀ b : Fin 1024, b.val < 544 → responseActionChunkMatches responseActionChunkTable b :=
  responseCoveredPrefix_extend (start := 512) (length := 32)
    (responseActionChunkMatches responseActionChunkTable) (by decide) responseActionChunkTable_upTo512 responseActionChunkTable_group_16

private theorem responseActionChunkTable_upTo576 : ∀ b : Fin 1024, b.val < 576 → responseActionChunkMatches responseActionChunkTable b :=
  responseCoveredPrefix_extend (start := 544) (length := 32)
    (responseActionChunkMatches responseActionChunkTable) (by decide) responseActionChunkTable_upTo544 responseActionChunkTable_group_17

private theorem responseActionChunkTable_upTo608 : ∀ b : Fin 1024, b.val < 608 → responseActionChunkMatches responseActionChunkTable b :=
  responseCoveredPrefix_extend (start := 576) (length := 32)
    (responseActionChunkMatches responseActionChunkTable) (by decide) responseActionChunkTable_upTo576 responseActionChunkTable_group_18

private theorem responseActionChunkTable_upTo640 : ∀ b : Fin 1024, b.val < 640 → responseActionChunkMatches responseActionChunkTable b :=
  responseCoveredPrefix_extend (start := 608) (length := 32)
    (responseActionChunkMatches responseActionChunkTable) (by decide) responseActionChunkTable_upTo608 responseActionChunkTable_group_19

private theorem responseActionChunkTable_upTo672 : ∀ b : Fin 1024, b.val < 672 → responseActionChunkMatches responseActionChunkTable b :=
  responseCoveredPrefix_extend (start := 640) (length := 32)
    (responseActionChunkMatches responseActionChunkTable) (by decide) responseActionChunkTable_upTo640 responseActionChunkTable_group_20

private theorem responseActionChunkTable_upTo704 : ∀ b : Fin 1024, b.val < 704 → responseActionChunkMatches responseActionChunkTable b :=
  responseCoveredPrefix_extend (start := 672) (length := 32)
    (responseActionChunkMatches responseActionChunkTable) (by decide) responseActionChunkTable_upTo672 responseActionChunkTable_group_21

private theorem responseActionChunkTable_upTo736 : ∀ b : Fin 1024, b.val < 736 → responseActionChunkMatches responseActionChunkTable b :=
  responseCoveredPrefix_extend (start := 704) (length := 32)
    (responseActionChunkMatches responseActionChunkTable) (by decide) responseActionChunkTable_upTo704 responseActionChunkTable_group_22

private theorem responseActionChunkTable_upTo768 : ∀ b : Fin 1024, b.val < 768 → responseActionChunkMatches responseActionChunkTable b :=
  responseCoveredPrefix_extend (start := 736) (length := 32)
    (responseActionChunkMatches responseActionChunkTable) (by decide) responseActionChunkTable_upTo736 responseActionChunkTable_group_23

private theorem responseActionChunkTable_upTo800 : ∀ b : Fin 1024, b.val < 800 → responseActionChunkMatches responseActionChunkTable b :=
  responseCoveredPrefix_extend (start := 768) (length := 32)
    (responseActionChunkMatches responseActionChunkTable) (by decide) responseActionChunkTable_upTo768 responseActionChunkTable_group_24

private theorem responseActionChunkTable_upTo832 : ∀ b : Fin 1024, b.val < 832 → responseActionChunkMatches responseActionChunkTable b :=
  responseCoveredPrefix_extend (start := 800) (length := 32)
    (responseActionChunkMatches responseActionChunkTable) (by decide) responseActionChunkTable_upTo800 responseActionChunkTable_group_25

private theorem responseActionChunkTable_upTo864 : ∀ b : Fin 1024, b.val < 864 → responseActionChunkMatches responseActionChunkTable b :=
  responseCoveredPrefix_extend (start := 832) (length := 32)
    (responseActionChunkMatches responseActionChunkTable) (by decide) responseActionChunkTable_upTo832 responseActionChunkTable_group_26

private theorem responseActionChunkTable_upTo896 : ∀ b : Fin 1024, b.val < 896 → responseActionChunkMatches responseActionChunkTable b :=
  responseCoveredPrefix_extend (start := 864) (length := 32)
    (responseActionChunkMatches responseActionChunkTable) (by decide) responseActionChunkTable_upTo864 responseActionChunkTable_group_27

private theorem responseActionChunkTable_upTo928 : ∀ b : Fin 1024, b.val < 928 → responseActionChunkMatches responseActionChunkTable b :=
  responseCoveredPrefix_extend (start := 896) (length := 32)
    (responseActionChunkMatches responseActionChunkTable) (by decide) responseActionChunkTable_upTo896 responseActionChunkTable_group_28

private theorem responseActionChunkTable_upTo960 : ∀ b : Fin 1024, b.val < 960 → responseActionChunkMatches responseActionChunkTable b :=
  responseCoveredPrefix_extend (start := 928) (length := 32)
    (responseActionChunkMatches responseActionChunkTable) (by decide) responseActionChunkTable_upTo928 responseActionChunkTable_group_29

private theorem responseActionChunkTable_upTo992 : ∀ b : Fin 1024, b.val < 992 → responseActionChunkMatches responseActionChunkTable b :=
  responseCoveredPrefix_extend (start := 960) (length := 32)
    (responseActionChunkMatches responseActionChunkTable) (by decide) responseActionChunkTable_upTo960 responseActionChunkTable_group_30

private theorem responseActionChunkTable_upTo1024 : ∀ b : Fin 1024, b.val < 1024 → responseActionChunkMatches responseActionChunkTable b :=
  responseCoveredPrefix_extend (start := 992) (length := 32)
    (responseActionChunkMatches responseActionChunkTable) (by decide) responseActionChunkTable_upTo992 responseActionChunkTable_group_31

theorem responseActionChunkTable_complete (c : Fin 1024) :
    responseActionChunkMatches responseActionChunkTable c :=
  responseActionChunkTable_upTo1024 c c.isLt

end QMA1D
