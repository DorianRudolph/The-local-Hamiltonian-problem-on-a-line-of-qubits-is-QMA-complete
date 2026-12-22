import QMA1D.ResponseChunkedActionComplete
import QMA1D.ResponseChunkedResidualPrefix
import QMA1D.ResidualGroups.Group00
import QMA1D.ResidualGroups.Group01
import QMA1D.ResidualGroups.Group02
import QMA1D.ResidualGroups.Group03
import QMA1D.ResidualGroups.Group04
import QMA1D.ResidualGroups.Group05
import QMA1D.ResidualGroups.Group06
import QMA1D.ResidualGroups.Group07
import QMA1D.ResidualGroups.Group08
import QMA1D.ResidualGroups.Group09
import QMA1D.ResidualGroups.Group10
import QMA1D.ResidualGroups.Group11
import QMA1D.ResidualGroups.Group12
import QMA1D.ResidualGroups.Group13
import QMA1D.ResidualGroups.Group14
import QMA1D.ResidualGroups.Group15
import QMA1D.ResidualGroups.Group16
import QMA1D.ResidualGroups.Group17
import QMA1D.ResidualGroups.Group18
import QMA1D.ResidualGroups.Group19
import QMA1D.ResidualGroups.Group20
import QMA1D.ResidualGroups.Group21
import QMA1D.ResidualGroups.Group22
import QMA1D.ResidualGroups.Group23
import QMA1D.ResidualGroups.Group24
import QMA1D.ResidualGroups.Group25
import QMA1D.ResidualGroups.Group26
import QMA1D.ResidualGroups.Group27
import QMA1D.ResidualGroups.Group28
import QMA1D.ResidualGroups.Group29
import QMA1D.ResidualGroups.Group30
import QMA1D.ResidualGroups.Group31
import QMA1D.ResponseBlockCoverage

/-! The complete Frobenius residual bound for the supplied inverse witness. -/

namespace QMA1D

open Matrix

private abbrev responseResidualChunkCap (b : Fin 1023) : Prop :=
  responseResidualBlockSquare (responseResidualOfChunkData responseActionChunkTable) b ≤ responseStoredResidualCap b

private theorem responseResidualChunkTable_upTo31 (b : Fin 1023) (hb : b.val < 31) : responseResidualChunkCap b := by
  change responseResidualBlockSquare (responseResidualOfChunkData responseActionChunkTable) b ≤ _
  rw [responseResidualOfChunkData_eq responseActionChunkTable responseActionChunkTable_complete]
  exact responseChunkedResidualBlock_prefix ⟨b.val, hb⟩

private theorem responseResidualChunkTable_upTo32 : ∀ b : Fin 1023, b.val < 32 → responseResidualChunkCap b :=
  responseCoveredPrefix_extend (start := 31) (length := 1)
    responseResidualChunkCap (by decide) responseResidualChunkTable_upTo31 responseResidualChunkTable_group_00

private theorem responseResidualChunkTable_upTo64 : ∀ b : Fin 1023, b.val < 64 → responseResidualChunkCap b :=
  responseCoveredPrefix_extend (start := 32) (length := 32)
    responseResidualChunkCap (by decide) responseResidualChunkTable_upTo32 responseResidualChunkTable_group_01

private theorem responseResidualChunkTable_upTo96 : ∀ b : Fin 1023, b.val < 96 → responseResidualChunkCap b :=
  responseCoveredPrefix_extend (start := 64) (length := 32)
    responseResidualChunkCap (by decide) responseResidualChunkTable_upTo64 responseResidualChunkTable_group_02

private theorem responseResidualChunkTable_upTo128 : ∀ b : Fin 1023, b.val < 128 → responseResidualChunkCap b :=
  responseCoveredPrefix_extend (start := 96) (length := 32)
    responseResidualChunkCap (by decide) responseResidualChunkTable_upTo96 responseResidualChunkTable_group_03

private theorem responseResidualChunkTable_upTo160 : ∀ b : Fin 1023, b.val < 160 → responseResidualChunkCap b :=
  responseCoveredPrefix_extend (start := 128) (length := 32)
    responseResidualChunkCap (by decide) responseResidualChunkTable_upTo128 responseResidualChunkTable_group_04

private theorem responseResidualChunkTable_upTo192 : ∀ b : Fin 1023, b.val < 192 → responseResidualChunkCap b :=
  responseCoveredPrefix_extend (start := 160) (length := 32)
    responseResidualChunkCap (by decide) responseResidualChunkTable_upTo160 responseResidualChunkTable_group_05

private theorem responseResidualChunkTable_upTo224 : ∀ b : Fin 1023, b.val < 224 → responseResidualChunkCap b :=
  responseCoveredPrefix_extend (start := 192) (length := 32)
    responseResidualChunkCap (by decide) responseResidualChunkTable_upTo192 responseResidualChunkTable_group_06

private theorem responseResidualChunkTable_upTo256 : ∀ b : Fin 1023, b.val < 256 → responseResidualChunkCap b :=
  responseCoveredPrefix_extend (start := 224) (length := 32)
    responseResidualChunkCap (by decide) responseResidualChunkTable_upTo224 responseResidualChunkTable_group_07

private theorem responseResidualChunkTable_upTo288 : ∀ b : Fin 1023, b.val < 288 → responseResidualChunkCap b :=
  responseCoveredPrefix_extend (start := 256) (length := 32)
    responseResidualChunkCap (by decide) responseResidualChunkTable_upTo256 responseResidualChunkTable_group_08

private theorem responseResidualChunkTable_upTo320 : ∀ b : Fin 1023, b.val < 320 → responseResidualChunkCap b :=
  responseCoveredPrefix_extend (start := 288) (length := 32)
    responseResidualChunkCap (by decide) responseResidualChunkTable_upTo288 responseResidualChunkTable_group_09

private theorem responseResidualChunkTable_upTo352 : ∀ b : Fin 1023, b.val < 352 → responseResidualChunkCap b :=
  responseCoveredPrefix_extend (start := 320) (length := 32)
    responseResidualChunkCap (by decide) responseResidualChunkTable_upTo320 responseResidualChunkTable_group_10

private theorem responseResidualChunkTable_upTo384 : ∀ b : Fin 1023, b.val < 384 → responseResidualChunkCap b :=
  responseCoveredPrefix_extend (start := 352) (length := 32)
    responseResidualChunkCap (by decide) responseResidualChunkTable_upTo352 responseResidualChunkTable_group_11

private theorem responseResidualChunkTable_upTo416 : ∀ b : Fin 1023, b.val < 416 → responseResidualChunkCap b :=
  responseCoveredPrefix_extend (start := 384) (length := 32)
    responseResidualChunkCap (by decide) responseResidualChunkTable_upTo384 responseResidualChunkTable_group_12

private theorem responseResidualChunkTable_upTo448 : ∀ b : Fin 1023, b.val < 448 → responseResidualChunkCap b :=
  responseCoveredPrefix_extend (start := 416) (length := 32)
    responseResidualChunkCap (by decide) responseResidualChunkTable_upTo416 responseResidualChunkTable_group_13

private theorem responseResidualChunkTable_upTo480 : ∀ b : Fin 1023, b.val < 480 → responseResidualChunkCap b :=
  responseCoveredPrefix_extend (start := 448) (length := 32)
    responseResidualChunkCap (by decide) responseResidualChunkTable_upTo448 responseResidualChunkTable_group_14

private theorem responseResidualChunkTable_upTo512 : ∀ b : Fin 1023, b.val < 512 → responseResidualChunkCap b :=
  responseCoveredPrefix_extend (start := 480) (length := 32)
    responseResidualChunkCap (by decide) responseResidualChunkTable_upTo480 responseResidualChunkTable_group_15

private theorem responseResidualChunkTable_upTo544 : ∀ b : Fin 1023, b.val < 544 → responseResidualChunkCap b :=
  responseCoveredPrefix_extend (start := 512) (length := 32)
    responseResidualChunkCap (by decide) responseResidualChunkTable_upTo512 responseResidualChunkTable_group_16

private theorem responseResidualChunkTable_upTo576 : ∀ b : Fin 1023, b.val < 576 → responseResidualChunkCap b :=
  responseCoveredPrefix_extend (start := 544) (length := 32)
    responseResidualChunkCap (by decide) responseResidualChunkTable_upTo544 responseResidualChunkTable_group_17

private theorem responseResidualChunkTable_upTo608 : ∀ b : Fin 1023, b.val < 608 → responseResidualChunkCap b :=
  responseCoveredPrefix_extend (start := 576) (length := 32)
    responseResidualChunkCap (by decide) responseResidualChunkTable_upTo576 responseResidualChunkTable_group_18

private theorem responseResidualChunkTable_upTo640 : ∀ b : Fin 1023, b.val < 640 → responseResidualChunkCap b :=
  responseCoveredPrefix_extend (start := 608) (length := 32)
    responseResidualChunkCap (by decide) responseResidualChunkTable_upTo608 responseResidualChunkTable_group_19

private theorem responseResidualChunkTable_upTo672 : ∀ b : Fin 1023, b.val < 672 → responseResidualChunkCap b :=
  responseCoveredPrefix_extend (start := 640) (length := 32)
    responseResidualChunkCap (by decide) responseResidualChunkTable_upTo640 responseResidualChunkTable_group_20

private theorem responseResidualChunkTable_upTo704 : ∀ b : Fin 1023, b.val < 704 → responseResidualChunkCap b :=
  responseCoveredPrefix_extend (start := 672) (length := 32)
    responseResidualChunkCap (by decide) responseResidualChunkTable_upTo672 responseResidualChunkTable_group_21

private theorem responseResidualChunkTable_upTo736 : ∀ b : Fin 1023, b.val < 736 → responseResidualChunkCap b :=
  responseCoveredPrefix_extend (start := 704) (length := 32)
    responseResidualChunkCap (by decide) responseResidualChunkTable_upTo704 responseResidualChunkTable_group_22

private theorem responseResidualChunkTable_upTo768 : ∀ b : Fin 1023, b.val < 768 → responseResidualChunkCap b :=
  responseCoveredPrefix_extend (start := 736) (length := 32)
    responseResidualChunkCap (by decide) responseResidualChunkTable_upTo736 responseResidualChunkTable_group_23

private theorem responseResidualChunkTable_upTo800 : ∀ b : Fin 1023, b.val < 800 → responseResidualChunkCap b :=
  responseCoveredPrefix_extend (start := 768) (length := 32)
    responseResidualChunkCap (by decide) responseResidualChunkTable_upTo768 responseResidualChunkTable_group_24

private theorem responseResidualChunkTable_upTo832 : ∀ b : Fin 1023, b.val < 832 → responseResidualChunkCap b :=
  responseCoveredPrefix_extend (start := 800) (length := 32)
    responseResidualChunkCap (by decide) responseResidualChunkTable_upTo800 responseResidualChunkTable_group_25

private theorem responseResidualChunkTable_upTo864 : ∀ b : Fin 1023, b.val < 864 → responseResidualChunkCap b :=
  responseCoveredPrefix_extend (start := 832) (length := 32)
    responseResidualChunkCap (by decide) responseResidualChunkTable_upTo832 responseResidualChunkTable_group_26

private theorem responseResidualChunkTable_upTo896 : ∀ b : Fin 1023, b.val < 896 → responseResidualChunkCap b :=
  responseCoveredPrefix_extend (start := 864) (length := 32)
    responseResidualChunkCap (by decide) responseResidualChunkTable_upTo864 responseResidualChunkTable_group_27

private theorem responseResidualChunkTable_upTo928 : ∀ b : Fin 1023, b.val < 928 → responseResidualChunkCap b :=
  responseCoveredPrefix_extend (start := 896) (length := 32)
    responseResidualChunkCap (by decide) responseResidualChunkTable_upTo896 responseResidualChunkTable_group_28

private theorem responseResidualChunkTable_upTo960 : ∀ b : Fin 1023, b.val < 960 → responseResidualChunkCap b :=
  responseCoveredPrefix_extend (start := 928) (length := 32)
    responseResidualChunkCap (by decide) responseResidualChunkTable_upTo928 responseResidualChunkTable_group_29

private theorem responseResidualChunkTable_upTo992 : ∀ b : Fin 1023, b.val < 992 → responseResidualChunkCap b :=
  responseCoveredPrefix_extend (start := 960) (length := 32)
    responseResidualChunkCap (by decide) responseResidualChunkTable_upTo960 responseResidualChunkTable_group_30

private theorem responseResidualChunkTable_upTo1023 : ∀ b : Fin 1023, b.val < 1023 → responseResidualChunkCap b :=
  responseCoveredPrefix_extend (start := 992) (length := 31)
    responseResidualChunkCap (by decide) responseResidualChunkTable_upTo992 responseResidualChunkTable_group_31

theorem responseResidualChunkTable_complete (b : Fin 1023) :
    responseResidualBlockSquare (responseResidualOfChunkData responseActionChunkTable) b ≤
      responseStoredResidualCap b :=
  responseResidualChunkTable_upTo1023 b b.isLt

theorem responseWholeWitnessResidual_checked :
    responseIntegerFrobeniusSq (responseComputedResidual responseWholeWitnessNumerator) ≤ (2 : ℤ)^544 := by
  rw [← responseResidualOfChunkData_eq responseActionChunkTable responseActionChunkTable_complete]
  exact responseIntegerFrobeniusSq_le_of_block_caps _ _ responseResidualChunkTable_complete
    responseStoredResidualCap_total

end QMA1D
