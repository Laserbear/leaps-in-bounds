import BookExtension.Intervals
import BookExtension.Moment2S14N31Pair5Part0
import BookExtension.Moment2S14N31Pair5Part1
import BookExtension.Moment2S14N31Pair5Part2
import BookExtension.Moment2S14N31Pair5Part3
import BookExtension.Moment2S14N31Pair5Part4
import BookExtension.Moment2S14N31Pair5Part5
import BookExtension.Moment2S14N31Pair5Part6
import BookExtension.Moment2S14N31Pair5Part7
import BookExtension.Moment2S14N31Pair5Part8
import BookExtension.Moment2S14N31Pair5Part9
import BookExtension.Moment2S14N31Pair5Part10
import BookExtension.Moment2S14N31Pair5Part11
import BookExtension.Moment2S14N31Pair5Part12
import BookExtension.Moment2S14N31Pair5Part13
import BookExtension.Moment2S14N31Pair5Part14
import BookExtension.Moment2S14N31Pair5Part15
import BookExtension.Moment2S14N31Pair5Part16
import BookExtension.Moment2S14N31Pair5Part17
import BookExtension.Moment2S14N31Pair5Part18
import BookExtension.Moment2S14N31Pair5Part19
import BookExtension.Moment2S14N31Pair5Part20
import BookExtension.Moment2S14N31Pair5Part21
import BookExtension.Moment2S14N31Pair5Part22
import BookExtension.Moment2S14N31Pair5Part23
import BookExtension.Moment2S14N31Pair5Part24
import BookExtension.Moment2S14N31Pair5Part25
import BookExtension.Moment2S14N31Pair5Part26
import BookExtension.Moment2S14N31Pair5Part27
import BookExtension.Moment2S14N31Pair5Part28
import BookExtension.Moment2S14N31Pair5Part29
import BookExtension.Moment2S14N31Pair5Part30
import BookExtension.Moment2S14N31Pair5Part31
import BookExtension.Moment2S14N31Pair5Part32
import BookExtension.Moment2S14N31Pair5Part33
import BookExtension.Moment2S14N31Pair5Part34
import BookExtension.Moment2S14N31Pair5Part35
import BookExtension.Moment2S14N31Pair5Part36
import BookExtension.Moment2S14N31Pair5Part37
import BookExtension.Moment2S14N31Pair5Part38
import BookExtension.Moment2S14N31Pair5Part39
import BookExtension.Moment2S14N31Pair5Part40
import BookExtension.Moment2S14N31Pair5Part41
import BookExtension.Moment2S14N31Pair5Part42
import BookExtension.Moment2S14N31Pair5Part43
import BookExtension.Moment2S14N31Pair5Part44
import BookExtension.Moment2S14N31Pair5Part45
import BookExtension.Moment2S14N31Pair5Part46
import BookExtension.Moment2S14N31Pair5Part47
import BookExtension.Moment2S14N31Pair5Part48
import BookExtension.Moment2S14N31Pair5Part49
import BookExtension.Moment2S14N31Pair5Part50
import BookExtension.Moment2S14N31Pair5Part51
import BookExtension.Moment2S14N31Pair5Part52
import BookExtension.Moment2S14N31Pair5Part53
import BookExtension.Moment2S14N31Pair5Part54
import BookExtension.Moment2S14N31Pair5Part55
import BookExtension.Moment2S14N31Pair5Part56
import BookExtension.Moment2S14N31Pair5Part57
import BookExtension.Moment2S14N31Pair5Part58
import BookExtension.Moment2S14N31Pair5Part59
import BookExtension.Moment2S14N31Pair5Part60
import BookExtension.Moment2S14N31Pair5Part61
import BookExtension.Moment2S14N31Pair5Part62
import BookExtension.Moment2S14N31Pair5Part63
import BookExtension.Moment2S14N31Pair5Part64
import BookExtension.Moment2S14N31Pair5Part65
import BookExtension.Moment2S14N31Pair5Part66
import BookExtension.Moment2S14N31Pair5Part67
import BookExtension.Moment2S14N31Pair5Part68
import BookExtension.Moment2S14N31Pair5Part69
import BookExtension.Moment2S14N31Pair5Part70
import BookExtension.Moment2S14N31Pair5Part71
import BookExtension.Moment2S14N31Pair5Part72
import BookExtension.Moment2S14N31Pair5Part73
import BookExtension.Moment2S14N31Pair5Part74
import BookExtension.Moment2S14N31Pair5Part75
import BookExtension.Moment2S14N31Pair5Part76
import BookExtension.Moment2S14N31Pair5Part77

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

private theorem expandM2S14N31Pair5 (i : ℕ) :
    chunkM2S14N31Pair5 i = combine (subM2S14N31Pair5 i) 32 := by
  unfold chunkM2S14N31Pair5 fourthGroup subM2S14N31Pair5
  rw [show (2:ℕ)^(4+1) = 32 by decide]

def pieceM2S14N31Pair5_0 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus blank partM2S14N31Pair5_0_0) partM2S14N31Pair5_0_1) partM2S14N31Pair5_0_2) partM2S14N31Pair5_0_3) partM2S14N31Pair5_0_4) partM2S14N31Pair5_0_5) partM2S14N31Pair5_0_6) partM2S14N31Pair5_0_8) partM2S14N31Pair5_0_9) partM2S14N31Pair5_0_11) partM2S14N31Pair5_0_13) partM2S14N31Pair5_0_16) partM2S14N31Pair5_0_17) partM2S14N31Pair5_0_18) partM2S14N31Pair5_0_19) partM2S14N31Pair5_0_21) partM2S14N31Pair5_0_25) partM2S14N31Pair5_0_27)

theorem eqM2S14N31Pair5_0 : chunkM2S14N31Pair5 0 = pieceM2S14N31Pair5_0 := by
  have a0 := startPack (subM2S14N31Pair5 0)
  have a1 := joinAt 0 1 1 rfl a0 spanM2S14N31Pair5_0_0
  have a2 := joinAt 1 1 2 rfl a1 spanM2S14N31Pair5_0_1
  have a3 := joinAt 2 1 3 rfl a2 spanM2S14N31Pair5_0_2
  have a4 := joinAt 3 1 4 rfl a3 spanM2S14N31Pair5_0_3
  have a5 := joinAt 4 1 5 rfl a4 spanM2S14N31Pair5_0_4
  have a6 := joinAt 5 1 6 rfl a5 spanM2S14N31Pair5_0_5
  have a8 := joinAt 6 2 8 rfl a6 spanM2S14N31Pair5_0_6
  have a9 := joinAt 8 1 9 rfl a8 spanM2S14N31Pair5_0_8
  have a11 := joinAt 9 2 11 rfl a9 spanM2S14N31Pair5_0_9
  have a13 := joinAt 11 2 13 rfl a11 spanM2S14N31Pair5_0_11
  have a16 := joinAt 13 3 16 rfl a13 spanM2S14N31Pair5_0_13
  have a17 := joinAt 16 1 17 rfl a16 spanM2S14N31Pair5_0_16
  have a18 := joinAt 17 1 18 rfl a17 spanM2S14N31Pair5_0_17
  have a19 := joinAt 18 1 19 rfl a18 spanM2S14N31Pair5_0_18
  have a21 := joinAt 19 2 21 rfl a19 spanM2S14N31Pair5_0_19
  have a25 := joinAt 21 4 25 rfl a21 spanM2S14N31Pair5_0_21
  have a27 := joinAt 25 2 27 rfl a25 spanM2S14N31Pair5_0_25
  have a32 := joinAt 27 5 32 rfl a27 spanM2S14N31Pair5_0_27
  exact (expandM2S14N31Pair5 0).trans a32

def pieceM2S14N31Pair5_1 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus blank partM2S14N31Pair5_1_0) partM2S14N31Pair5_1_1) partM2S14N31Pair5_1_2) partM2S14N31Pair5_1_4) partM2S14N31Pair5_1_5) partM2S14N31Pair5_1_8) partM2S14N31Pair5_1_9) partM2S14N31Pair5_1_12) partM2S14N31Pair5_1_16) partM2S14N31Pair5_1_17) partM2S14N31Pair5_1_19) partM2S14N31Pair5_1_24) partM2S14N31Pair5_1_26)

theorem eqM2S14N31Pair5_1 : chunkM2S14N31Pair5 1 = pieceM2S14N31Pair5_1 := by
  have a0 := startPack (subM2S14N31Pair5 1)
  have a1 := joinAt 0 1 1 rfl a0 spanM2S14N31Pair5_1_0
  have a2 := joinAt 1 1 2 rfl a1 spanM2S14N31Pair5_1_1
  have a4 := joinAt 2 2 4 rfl a2 spanM2S14N31Pair5_1_2
  have a5 := joinAt 4 1 5 rfl a4 spanM2S14N31Pair5_1_4
  have a8 := joinAt 5 3 8 rfl a5 spanM2S14N31Pair5_1_5
  have a9 := joinAt 8 1 9 rfl a8 spanM2S14N31Pair5_1_8
  have a12 := joinAt 9 3 12 rfl a9 spanM2S14N31Pair5_1_9
  have a16 := joinAt 12 4 16 rfl a12 spanM2S14N31Pair5_1_12
  have a17 := joinAt 16 1 17 rfl a16 spanM2S14N31Pair5_1_16
  have a19 := joinAt 17 2 19 rfl a17 spanM2S14N31Pair5_1_17
  have a24 := joinAt 19 5 24 rfl a19 spanM2S14N31Pair5_1_19
  have a26 := joinAt 24 2 26 rfl a24 spanM2S14N31Pair5_1_24
  have a32 := joinAt 26 6 32 rfl a26 spanM2S14N31Pair5_1_26
  exact (expandM2S14N31Pair5 1).trans a32

def pieceM2S14N31Pair5_2 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus blank partM2S14N31Pair5_2_0) partM2S14N31Pair5_2_1) partM2S14N31Pair5_2_2) partM2S14N31Pair5_2_3) partM2S14N31Pair5_2_4) partM2S14N31Pair5_2_6) partM2S14N31Pair5_2_9) partM2S14N31Pair5_2_11) partM2S14N31Pair5_2_13) partM2S14N31Pair5_2_17) partM2S14N31Pair5_2_19) partM2S14N31Pair5_2_24) partM2S14N31Pair5_2_26)

theorem eqM2S14N31Pair5_2 : chunkM2S14N31Pair5 2 = pieceM2S14N31Pair5_2 := by
  have a0 := startPack (subM2S14N31Pair5 2)
  have a1 := joinAt 0 1 1 rfl a0 spanM2S14N31Pair5_2_0
  have a2 := joinAt 1 1 2 rfl a1 spanM2S14N31Pair5_2_1
  have a3 := joinAt 2 1 3 rfl a2 spanM2S14N31Pair5_2_2
  have a4 := joinAt 3 1 4 rfl a3 spanM2S14N31Pair5_2_3
  have a6 := joinAt 4 2 6 rfl a4 spanM2S14N31Pair5_2_4
  have a9 := joinAt 6 3 9 rfl a6 spanM2S14N31Pair5_2_6
  have a11 := joinAt 9 2 11 rfl a9 spanM2S14N31Pair5_2_9
  have a13 := joinAt 11 2 13 rfl a11 spanM2S14N31Pair5_2_11
  have a17 := joinAt 13 4 17 rfl a13 spanM2S14N31Pair5_2_13
  have a19 := joinAt 17 2 19 rfl a17 spanM2S14N31Pair5_2_17
  have a24 := joinAt 19 5 24 rfl a19 spanM2S14N31Pair5_2_19
  have a26 := joinAt 24 2 26 rfl a24 spanM2S14N31Pair5_2_24
  have a32 := joinAt 26 6 32 rfl a26 spanM2S14N31Pair5_2_26
  exact (expandM2S14N31Pair5 2).trans a32

def pieceM2S14N31Pair5_3 : Packet := (plus (plus (plus (plus (plus (plus blank partM2S14N31Pair5_3_0) partM2S14N31Pair5_3_2) partM2S14N31Pair5_3_8) partM2S14N31Pair5_3_12) partM2S14N31Pair5_3_18) partM2S14N31Pair5_3_26)

theorem eqM2S14N31Pair5_3 : chunkM2S14N31Pair5 3 = pieceM2S14N31Pair5_3 := by
  have a0 := startPack (subM2S14N31Pair5 3)
  have a2 := joinAt 0 2 2 rfl a0 spanM2S14N31Pair5_3_0
  have a8 := joinAt 2 6 8 rfl a2 spanM2S14N31Pair5_3_2
  have a12 := joinAt 8 4 12 rfl a8 spanM2S14N31Pair5_3_8
  have a18 := joinAt 12 6 18 rfl a12 spanM2S14N31Pair5_3_12
  have a26 := joinAt 18 8 26 rfl a18 spanM2S14N31Pair5_3_18
  have a32 := joinAt 26 6 32 rfl a26 spanM2S14N31Pair5_3_26
  exact (expandM2S14N31Pair5 3).trans a32

def pieceM2S14N31Pair5_4 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus blank partM2S14N31Pair5_4_0) partM2S14N31Pair5_4_1) partM2S14N31Pair5_4_2) partM2S14N31Pair5_4_3) partM2S14N31Pair5_4_4) partM2S14N31Pair5_4_5) partM2S14N31Pair5_4_7) partM2S14N31Pair5_4_9) partM2S14N31Pair5_4_12) partM2S14N31Pair5_4_16) partM2S14N31Pair5_4_17) partM2S14N31Pair5_4_18) partM2S14N31Pair5_4_20) partM2S14N31Pair5_4_24) partM2S14N31Pair5_4_26)

theorem eqM2S14N31Pair5_4 : chunkM2S14N31Pair5 4 = pieceM2S14N31Pair5_4 := by
  have a0 := startPack (subM2S14N31Pair5 4)
  have a1 := joinAt 0 1 1 rfl a0 spanM2S14N31Pair5_4_0
  have a2 := joinAt 1 1 2 rfl a1 spanM2S14N31Pair5_4_1
  have a3 := joinAt 2 1 3 rfl a2 spanM2S14N31Pair5_4_2
  have a4 := joinAt 3 1 4 rfl a3 spanM2S14N31Pair5_4_3
  have a5 := joinAt 4 1 5 rfl a4 spanM2S14N31Pair5_4_4
  have a7 := joinAt 5 2 7 rfl a5 spanM2S14N31Pair5_4_5
  have a9 := joinAt 7 2 9 rfl a7 spanM2S14N31Pair5_4_7
  have a12 := joinAt 9 3 12 rfl a9 spanM2S14N31Pair5_4_9
  have a16 := joinAt 12 4 16 rfl a12 spanM2S14N31Pair5_4_12
  have a17 := joinAt 16 1 17 rfl a16 spanM2S14N31Pair5_4_16
  have a18 := joinAt 17 1 18 rfl a17 spanM2S14N31Pair5_4_17
  have a20 := joinAt 18 2 20 rfl a18 spanM2S14N31Pair5_4_18
  have a24 := joinAt 20 4 24 rfl a20 spanM2S14N31Pair5_4_20
  have a26 := joinAt 24 2 26 rfl a24 spanM2S14N31Pair5_4_24
  have a32 := joinAt 26 6 32 rfl a26 spanM2S14N31Pair5_4_26
  exact (expandM2S14N31Pair5 4).trans a32

def pieceM2S14N31Pair5_5 : Packet := (plus (plus (plus (plus (plus blank partM2S14N31Pair5_5_0) partM2S14N31Pair5_5_2) partM2S14N31Pair5_5_6) partM2S14N31Pair5_5_16) partM2S14N31Pair5_5_21)

theorem eqM2S14N31Pair5_5 : chunkM2S14N31Pair5 5 = pieceM2S14N31Pair5_5 := by
  have a0 := startPack (subM2S14N31Pair5 5)
  have a2 := joinAt 0 2 2 rfl a0 spanM2S14N31Pair5_5_0
  have a6 := joinAt 2 4 6 rfl a2 spanM2S14N31Pair5_5_2
  have a16 := joinAt 6 10 16 rfl a6 spanM2S14N31Pair5_5_6
  have a21 := joinAt 16 5 21 rfl a16 spanM2S14N31Pair5_5_16
  have a32 := joinAt 21 11 32 rfl a21 spanM2S14N31Pair5_5_21
  exact (expandM2S14N31Pair5 5).trans a32

def pieceM2S14N31Pair5_6 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus (plus blank partM2S14N31Pair5_6_0) partM2S14N31Pair5_6_1) partM2S14N31Pair5_6_3) partM2S14N31Pair5_6_5) partM2S14N31Pair5_6_8) partM2S14N31Pair5_6_12) partM2S14N31Pair5_6_17) partM2S14N31Pair5_6_19) partM2S14N31Pair5_6_25)

theorem eqM2S14N31Pair5_6 : chunkM2S14N31Pair5 6 = pieceM2S14N31Pair5_6 := by
  have a0 := startPack (subM2S14N31Pair5 6)
  have a1 := joinAt 0 1 1 rfl a0 spanM2S14N31Pair5_6_0
  have a3 := joinAt 1 2 3 rfl a1 spanM2S14N31Pair5_6_1
  have a5 := joinAt 3 2 5 rfl a3 spanM2S14N31Pair5_6_3
  have a8 := joinAt 5 3 8 rfl a5 spanM2S14N31Pair5_6_5
  have a12 := joinAt 8 4 12 rfl a8 spanM2S14N31Pair5_6_8
  have a17 := joinAt 12 5 17 rfl a12 spanM2S14N31Pair5_6_12
  have a19 := joinAt 17 2 19 rfl a17 spanM2S14N31Pair5_6_17
  have a25 := joinAt 19 6 25 rfl a19 spanM2S14N31Pair5_6_19
  have a32 := joinAt 25 7 32 rfl a25 spanM2S14N31Pair5_6_25
  exact (expandM2S14N31Pair5 6).trans a32

def pieceM2S14N31Pair5_7 : Packet := (plus blank partM2S14N31Pair5_7_0)

theorem eqM2S14N31Pair5_7 : chunkM2S14N31Pair5 7 = pieceM2S14N31Pair5_7 := by
  have a0 := startPack (subM2S14N31Pair5 7)
  have a32 := joinAt 0 32 32 rfl a0 spanM2S14N31Pair5_7_0
  exact (expandM2S14N31Pair5 7).trans a32

def pieceM2S14N31Pair5_8 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus blank partM2S14N31Pair5_8_0) partM2S14N31Pair5_8_1) partM2S14N31Pair5_8_2) partM2S14N31Pair5_8_3) partM2S14N31Pair5_8_4) partM2S14N31Pair5_8_5) partM2S14N31Pair5_8_7) partM2S14N31Pair5_8_9) partM2S14N31Pair5_8_11) partM2S14N31Pair5_8_13) partM2S14N31Pair5_8_16) partM2S14N31Pair5_8_18) partM2S14N31Pair5_8_20) partM2S14N31Pair5_8_25)

theorem eqM2S14N31Pair5_8 : chunkM2S14N31Pair5 8 = pieceM2S14N31Pair5_8 := by
  have a0 := startPack (subM2S14N31Pair5 8)
  have a1 := joinAt 0 1 1 rfl a0 spanM2S14N31Pair5_8_0
  have a2 := joinAt 1 1 2 rfl a1 spanM2S14N31Pair5_8_1
  have a3 := joinAt 2 1 3 rfl a2 spanM2S14N31Pair5_8_2
  have a4 := joinAt 3 1 4 rfl a3 spanM2S14N31Pair5_8_3
  have a5 := joinAt 4 1 5 rfl a4 spanM2S14N31Pair5_8_4
  have a7 := joinAt 5 2 7 rfl a5 spanM2S14N31Pair5_8_5
  have a9 := joinAt 7 2 9 rfl a7 spanM2S14N31Pair5_8_7
  have a11 := joinAt 9 2 11 rfl a9 spanM2S14N31Pair5_8_9
  have a13 := joinAt 11 2 13 rfl a11 spanM2S14N31Pair5_8_11
  have a16 := joinAt 13 3 16 rfl a13 spanM2S14N31Pair5_8_13
  have a18 := joinAt 16 2 18 rfl a16 spanM2S14N31Pair5_8_16
  have a20 := joinAt 18 2 20 rfl a18 spanM2S14N31Pair5_8_18
  have a25 := joinAt 20 5 25 rfl a20 spanM2S14N31Pair5_8_20
  have a32 := joinAt 25 7 32 rfl a25 spanM2S14N31Pair5_8_25
  exact (expandM2S14N31Pair5 8).trans a32

def pieceM2S14N31Pair5_9 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus blank partM2S14N31Pair5_9_0) partM2S14N31Pair5_9_1) partM2S14N31Pair5_9_3) partM2S14N31Pair5_9_5) partM2S14N31Pair5_9_8) partM2S14N31Pair5_9_10) partM2S14N31Pair5_9_16) partM2S14N31Pair5_9_18) partM2S14N31Pair5_9_24) partM2S14N31Pair5_9_28)

theorem eqM2S14N31Pair5_9 : chunkM2S14N31Pair5 9 = pieceM2S14N31Pair5_9 := by
  have a0 := startPack (subM2S14N31Pair5 9)
  have a1 := joinAt 0 1 1 rfl a0 spanM2S14N31Pair5_9_0
  have a3 := joinAt 1 2 3 rfl a1 spanM2S14N31Pair5_9_1
  have a5 := joinAt 3 2 5 rfl a3 spanM2S14N31Pair5_9_3
  have a8 := joinAt 5 3 8 rfl a5 spanM2S14N31Pair5_9_5
  have a10 := joinAt 8 2 10 rfl a8 spanM2S14N31Pair5_9_8
  have a16 := joinAt 10 6 16 rfl a10 spanM2S14N31Pair5_9_10
  have a18 := joinAt 16 2 18 rfl a16 spanM2S14N31Pair5_9_16
  have a24 := joinAt 18 6 24 rfl a18 spanM2S14N31Pair5_9_18
  have a28 := joinAt 24 4 28 rfl a24 spanM2S14N31Pair5_9_24
  have a32 := joinAt 28 4 32 rfl a28 spanM2S14N31Pair5_9_28
  exact (expandM2S14N31Pair5 9).trans a32

def pieceM2S14N31Pair5_10 : Packet := (plus (plus (plus (plus (plus blank partM2S14N31Pair5_10_0) partM2S14N31Pair5_10_3) partM2S14N31Pair5_10_8) partM2S14N31Pair5_10_12) partM2S14N31Pair5_10_24)

theorem eqM2S14N31Pair5_10 : chunkM2S14N31Pair5 10 = pieceM2S14N31Pair5_10 := by
  have a0 := startPack (subM2S14N31Pair5 10)
  have a3 := joinAt 0 3 3 rfl a0 spanM2S14N31Pair5_10_0
  have a8 := joinAt 3 5 8 rfl a3 spanM2S14N31Pair5_10_3
  have a12 := joinAt 8 4 12 rfl a8 spanM2S14N31Pair5_10_8
  have a24 := joinAt 12 12 24 rfl a12 spanM2S14N31Pair5_10_12
  have a32 := joinAt 24 8 32 rfl a24 spanM2S14N31Pair5_10_24
  exact (expandM2S14N31Pair5 10).trans a32

def pieceM2S14N31Pair5_11 : Packet := (plus blank partM2S14N31Pair5_11_0)

theorem eqM2S14N31Pair5_11 : chunkM2S14N31Pair5 11 = pieceM2S14N31Pair5_11 := by
  have a0 := startPack (subM2S14N31Pair5 11)
  have a32 := joinAt 0 32 32 rfl a0 spanM2S14N31Pair5_11_0
  exact (expandM2S14N31Pair5 11).trans a32

def pieceM2S14N31Pair5_12 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus (plus blank partM2S14N31Pair5_12_0) partM2S14N31Pair5_12_1) partM2S14N31Pair5_12_2) partM2S14N31Pair5_12_4) partM2S14N31Pair5_12_6) partM2S14N31Pair5_12_9) partM2S14N31Pair5_12_13) partM2S14N31Pair5_12_18) partM2S14N31Pair5_12_24)

theorem eqM2S14N31Pair5_12 : chunkM2S14N31Pair5 12 = pieceM2S14N31Pair5_12 := by
  have a0 := startPack (subM2S14N31Pair5 12)
  have a1 := joinAt 0 1 1 rfl a0 spanM2S14N31Pair5_12_0
  have a2 := joinAt 1 1 2 rfl a1 spanM2S14N31Pair5_12_1
  have a4 := joinAt 2 2 4 rfl a2 spanM2S14N31Pair5_12_2
  have a6 := joinAt 4 2 6 rfl a4 spanM2S14N31Pair5_12_4
  have a9 := joinAt 6 3 9 rfl a6 spanM2S14N31Pair5_12_6
  have a13 := joinAt 9 4 13 rfl a9 spanM2S14N31Pair5_12_9
  have a18 := joinAt 13 5 18 rfl a13 spanM2S14N31Pair5_12_13
  have a24 := joinAt 18 6 24 rfl a18 spanM2S14N31Pair5_12_18
  have a32 := joinAt 24 8 32 rfl a24 spanM2S14N31Pair5_12_24
  exact (expandM2S14N31Pair5 12).trans a32

def pieceM2S14N31Pair5_13 : Packet := (plus (plus (plus (plus blank partM2S14N31Pair5_13_0) partM2S14N31Pair5_13_4) partM2S14N31Pair5_13_12) partM2S14N31Pair5_13_24)

theorem eqM2S14N31Pair5_13 : chunkM2S14N31Pair5 13 = pieceM2S14N31Pair5_13 := by
  have a0 := startPack (subM2S14N31Pair5 13)
  have a4 := joinAt 0 4 4 rfl a0 spanM2S14N31Pair5_13_0
  have a12 := joinAt 4 8 12 rfl a4 spanM2S14N31Pair5_13_4
  have a24 := joinAt 12 12 24 rfl a12 spanM2S14N31Pair5_13_12
  have a32 := joinAt 24 8 32 rfl a24 spanM2S14N31Pair5_13_24
  exact (expandM2S14N31Pair5 13).trans a32

def pieceM2S14N31Pair5_14 : Packet := (plus (plus (plus (plus blank partM2S14N31Pair5_14_0) partM2S14N31Pair5_14_3) partM2S14N31Pair5_14_9) partM2S14N31Pair5_14_18)

theorem eqM2S14N31Pair5_14 : chunkM2S14N31Pair5 14 = pieceM2S14N31Pair5_14 := by
  have a0 := startPack (subM2S14N31Pair5 14)
  have a3 := joinAt 0 3 3 rfl a0 spanM2S14N31Pair5_14_0
  have a9 := joinAt 3 6 9 rfl a3 spanM2S14N31Pair5_14_3
  have a18 := joinAt 9 9 18 rfl a9 spanM2S14N31Pair5_14_9
  have a32 := joinAt 18 14 32 rfl a18 spanM2S14N31Pair5_14_18
  exact (expandM2S14N31Pair5 14).trans a32

def pieceM2S14N31Pair5_15 : Packet := (plus blank partM2S14N31Pair5_15_0)

theorem eqM2S14N31Pair5_15 : chunkM2S14N31Pair5 15 = pieceM2S14N31Pair5_15 := by
  have a0 := startPack (subM2S14N31Pair5 15)
  have a32 := joinAt 0 32 32 rfl a0 spanM2S14N31Pair5_15_0
  exact (expandM2S14N31Pair5 15).trans a32

def allM2S14N31Pair5 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus blank pieceM2S14N31Pair5_0) pieceM2S14N31Pair5_1) pieceM2S14N31Pair5_2) pieceM2S14N31Pair5_3) pieceM2S14N31Pair5_4) pieceM2S14N31Pair5_5) pieceM2S14N31Pair5_6) pieceM2S14N31Pair5_7) pieceM2S14N31Pair5_8) pieceM2S14N31Pair5_9) pieceM2S14N31Pair5_10) pieceM2S14N31Pair5_11) pieceM2S14N31Pair5_12) pieceM2S14N31Pair5_13) pieceM2S14N31Pair5_14) pieceM2S14N31Pair5_15)

theorem paidM2S14N31Pair5 {A : Mat 31} (h : Avoiding 1 13 A) :
    Nonpos (freq A 8 S2_8) allM2S14N31Pair5 := by
  have eq : combine chunkM2S14N31Pair5 16 = allM2S14N31Pair5 := by
    have a0 := startPack chunkM2S14N31Pair5
    have a1 := growAt 0 1 rfl a0 eqM2S14N31Pair5_0
    have a2 := growAt 1 2 rfl a1 eqM2S14N31Pair5_1
    have a3 := growAt 2 3 rfl a2 eqM2S14N31Pair5_2
    have a4 := growAt 3 4 rfl a3 eqM2S14N31Pair5_3
    have a5 := growAt 4 5 rfl a4 eqM2S14N31Pair5_4
    have a6 := growAt 5 6 rfl a5 eqM2S14N31Pair5_5
    have a7 := growAt 6 7 rfl a6 eqM2S14N31Pair5_6
    have a8 := growAt 7 8 rfl a7 eqM2S14N31Pair5_7
    have a9 := growAt 8 9 rfl a8 eqM2S14N31Pair5_8
    have a10 := growAt 9 10 rfl a9 eqM2S14N31Pair5_9
    have a11 := growAt 10 11 rfl a10 eqM2S14N31Pair5_10
    have a12 := growAt 11 12 rfl a11 eqM2S14N31Pair5_11
    have a13 := growAt 12 13 rfl a12 eqM2S14N31Pair5_12
    have a14 := growAt 13 14 rfl a13 eqM2S14N31Pair5_13
    have a15 := growAt 14 15 rfl a14 eqM2S14N31Pair5_14
    have a16 := growAt 15 16 rfl a15 eqM2S14N31Pair5_15
    exact a16
  rw [←eq]
  exact pairs_ok h (by decide) (by decide) V2_4 V2_5 V2_6 V2_7 (i:=5) (by decide) rowM2S14N31Pair5

end BookExtension.Flags
