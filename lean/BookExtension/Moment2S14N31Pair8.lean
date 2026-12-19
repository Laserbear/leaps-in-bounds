import BookExtension.Intervals
import BookExtension.Moment2S14N31Pair8Part0
import BookExtension.Moment2S14N31Pair8Part1
import BookExtension.Moment2S14N31Pair8Part2
import BookExtension.Moment2S14N31Pair8Part3
import BookExtension.Moment2S14N31Pair8Part4
import BookExtension.Moment2S14N31Pair8Part5
import BookExtension.Moment2S14N31Pair8Part6
import BookExtension.Moment2S14N31Pair8Part7
import BookExtension.Moment2S14N31Pair8Part8
import BookExtension.Moment2S14N31Pair8Part9
import BookExtension.Moment2S14N31Pair8Part10
import BookExtension.Moment2S14N31Pair8Part11
import BookExtension.Moment2S14N31Pair8Part12
import BookExtension.Moment2S14N31Pair8Part13
import BookExtension.Moment2S14N31Pair8Part14
import BookExtension.Moment2S14N31Pair8Part15
import BookExtension.Moment2S14N31Pair8Part16
import BookExtension.Moment2S14N31Pair8Part17
import BookExtension.Moment2S14N31Pair8Part18
import BookExtension.Moment2S14N31Pair8Part19
import BookExtension.Moment2S14N31Pair8Part20
import BookExtension.Moment2S14N31Pair8Part21
import BookExtension.Moment2S14N31Pair8Part22
import BookExtension.Moment2S14N31Pair8Part23
import BookExtension.Moment2S14N31Pair8Part24
import BookExtension.Moment2S14N31Pair8Part25
import BookExtension.Moment2S14N31Pair8Part26
import BookExtension.Moment2S14N31Pair8Part27
import BookExtension.Moment2S14N31Pair8Part28
import BookExtension.Moment2S14N31Pair8Part29
import BookExtension.Moment2S14N31Pair8Part30
import BookExtension.Moment2S14N31Pair8Part31
import BookExtension.Moment2S14N31Pair8Part32
import BookExtension.Moment2S14N31Pair8Part33
import BookExtension.Moment2S14N31Pair8Part34
import BookExtension.Moment2S14N31Pair8Part35
import BookExtension.Moment2S14N31Pair8Part36
import BookExtension.Moment2S14N31Pair8Part37
import BookExtension.Moment2S14N31Pair8Part38
import BookExtension.Moment2S14N31Pair8Part39
import BookExtension.Moment2S14N31Pair8Part40
import BookExtension.Moment2S14N31Pair8Part41
import BookExtension.Moment2S14N31Pair8Part42
import BookExtension.Moment2S14N31Pair8Part43
import BookExtension.Moment2S14N31Pair8Part44

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

private theorem expandM2S14N31Pair8 (i : ℕ) :
    chunkM2S14N31Pair8 i = combine (subM2S14N31Pair8 i) 32 := by
  unfold chunkM2S14N31Pair8 fourthGroup subM2S14N31Pair8
  rw [show (2:ℕ)^(4+1) = 32 by decide]

def pieceM2S14N31Pair8_0 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus blank partM2S14N31Pair8_0_0) partM2S14N31Pair8_0_1) partM2S14N31Pair8_0_2) partM2S14N31Pair8_0_4) partM2S14N31Pair8_0_6) partM2S14N31Pair8_0_8) partM2S14N31Pair8_0_10) partM2S14N31Pair8_0_13) partM2S14N31Pair8_0_17) partM2S14N31Pair8_0_19) partM2S14N31Pair8_0_24)

theorem eqM2S14N31Pair8_0 : chunkM2S14N31Pair8 0 = pieceM2S14N31Pair8_0 := by
  have a0 := startPack (subM2S14N31Pair8 0)
  have a1 := joinAt 0 1 1 rfl a0 spanM2S14N31Pair8_0_0
  have a2 := joinAt 1 1 2 rfl a1 spanM2S14N31Pair8_0_1
  have a4 := joinAt 2 2 4 rfl a2 spanM2S14N31Pair8_0_2
  have a6 := joinAt 4 2 6 rfl a4 spanM2S14N31Pair8_0_4
  have a8 := joinAt 6 2 8 rfl a6 spanM2S14N31Pair8_0_6
  have a10 := joinAt 8 2 10 rfl a8 spanM2S14N31Pair8_0_8
  have a13 := joinAt 10 3 13 rfl a10 spanM2S14N31Pair8_0_10
  have a17 := joinAt 13 4 17 rfl a13 spanM2S14N31Pair8_0_13
  have a19 := joinAt 17 2 19 rfl a17 spanM2S14N31Pair8_0_17
  have a24 := joinAt 19 5 24 rfl a19 spanM2S14N31Pair8_0_19
  have a32 := joinAt 24 8 32 rfl a24 spanM2S14N31Pair8_0_24
  exact (expandM2S14N31Pair8 0).trans a32

def pieceM2S14N31Pair8_1 : Packet := (plus (plus (plus (plus (plus (plus (plus blank partM2S14N31Pair8_1_0) partM2S14N31Pair8_1_2) partM2S14N31Pair8_1_4) partM2S14N31Pair8_1_8) partM2S14N31Pair8_1_12) partM2S14N31Pair8_1_17) partM2S14N31Pair8_1_20)

theorem eqM2S14N31Pair8_1 : chunkM2S14N31Pair8 1 = pieceM2S14N31Pair8_1 := by
  have a0 := startPack (subM2S14N31Pair8 1)
  have a2 := joinAt 0 2 2 rfl a0 spanM2S14N31Pair8_1_0
  have a4 := joinAt 2 2 4 rfl a2 spanM2S14N31Pair8_1_2
  have a8 := joinAt 4 4 8 rfl a4 spanM2S14N31Pair8_1_4
  have a12 := joinAt 8 4 12 rfl a8 spanM2S14N31Pair8_1_8
  have a17 := joinAt 12 5 17 rfl a12 spanM2S14N31Pair8_1_12
  have a20 := joinAt 17 3 20 rfl a17 spanM2S14N31Pair8_1_17
  have a32 := joinAt 20 12 32 rfl a20 spanM2S14N31Pair8_1_20
  exact (expandM2S14N31Pair8 1).trans a32

def pieceM2S14N31Pair8_2 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus blank partM2S14N31Pair8_2_0) partM2S14N31Pair8_2_2) partM2S14N31Pair8_2_4) partM2S14N31Pair8_2_8) partM2S14N31Pair8_2_11) partM2S14N31Pair8_2_16) partM2S14N31Pair8_2_18) partM2S14N31Pair8_2_24)

theorem eqM2S14N31Pair8_2 : chunkM2S14N31Pair8 2 = pieceM2S14N31Pair8_2 := by
  have a0 := startPack (subM2S14N31Pair8 2)
  have a2 := joinAt 0 2 2 rfl a0 spanM2S14N31Pair8_2_0
  have a4 := joinAt 2 2 4 rfl a2 spanM2S14N31Pair8_2_2
  have a8 := joinAt 4 4 8 rfl a4 spanM2S14N31Pair8_2_4
  have a11 := joinAt 8 3 11 rfl a8 spanM2S14N31Pair8_2_8
  have a16 := joinAt 11 5 16 rfl a11 spanM2S14N31Pair8_2_11
  have a18 := joinAt 16 2 18 rfl a16 spanM2S14N31Pair8_2_16
  have a24 := joinAt 18 6 24 rfl a18 spanM2S14N31Pair8_2_18
  have a32 := joinAt 24 8 32 rfl a24 spanM2S14N31Pair8_2_24
  exact (expandM2S14N31Pair8 2).trans a32

def pieceM2S14N31Pair8_3 : Packet := (plus (plus (plus blank partM2S14N31Pair8_3_0) partM2S14N31Pair8_3_8) partM2S14N31Pair8_3_17)

theorem eqM2S14N31Pair8_3 : chunkM2S14N31Pair8 3 = pieceM2S14N31Pair8_3 := by
  have a0 := startPack (subM2S14N31Pair8 3)
  have a8 := joinAt 0 8 8 rfl a0 spanM2S14N31Pair8_3_0
  have a17 := joinAt 8 9 17 rfl a8 spanM2S14N31Pair8_3_8
  have a32 := joinAt 17 15 32 rfl a17 spanM2S14N31Pair8_3_17
  exact (expandM2S14N31Pair8 3).trans a32

def pieceM2S14N31Pair8_4 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus blank partM2S14N31Pair8_4_0) partM2S14N31Pair8_4_2) partM2S14N31Pair8_4_4) partM2S14N31Pair8_4_7) partM2S14N31Pair8_4_10) partM2S14N31Pair8_4_16) partM2S14N31Pair8_4_18) partM2S14N31Pair8_4_24)

theorem eqM2S14N31Pair8_4 : chunkM2S14N31Pair8 4 = pieceM2S14N31Pair8_4 := by
  have a0 := startPack (subM2S14N31Pair8 4)
  have a2 := joinAt 0 2 2 rfl a0 spanM2S14N31Pair8_4_0
  have a4 := joinAt 2 2 4 rfl a2 spanM2S14N31Pair8_4_2
  have a7 := joinAt 4 3 7 rfl a4 spanM2S14N31Pair8_4_4
  have a10 := joinAt 7 3 10 rfl a7 spanM2S14N31Pair8_4_7
  have a16 := joinAt 10 6 16 rfl a10 spanM2S14N31Pair8_4_10
  have a18 := joinAt 16 2 18 rfl a16 spanM2S14N31Pair8_4_16
  have a24 := joinAt 18 6 24 rfl a18 spanM2S14N31Pair8_4_18
  have a32 := joinAt 24 8 32 rfl a24 spanM2S14N31Pair8_4_24
  exact (expandM2S14N31Pair8 4).trans a32

def pieceM2S14N31Pair8_5 : Packet := (plus (plus (plus blank partM2S14N31Pair8_5_0) partM2S14N31Pair8_5_5) partM2S14N31Pair8_5_17)

theorem eqM2S14N31Pair8_5 : chunkM2S14N31Pair8 5 = pieceM2S14N31Pair8_5 := by
  have a0 := startPack (subM2S14N31Pair8 5)
  have a5 := joinAt 0 5 5 rfl a0 spanM2S14N31Pair8_5_0
  have a17 := joinAt 5 12 17 rfl a5 spanM2S14N31Pair8_5_5
  have a32 := joinAt 17 15 32 rfl a17 spanM2S14N31Pair8_5_17
  exact (expandM2S14N31Pair8 5).trans a32

def pieceM2S14N31Pair8_6 : Packet := (plus (plus (plus (plus (plus (plus blank partM2S14N31Pair8_6_0) partM2S14N31Pair8_6_2) partM2S14N31Pair8_6_5) partM2S14N31Pair8_6_10) partM2S14N31Pair8_6_17) partM2S14N31Pair8_6_24)

theorem eqM2S14N31Pair8_6 : chunkM2S14N31Pair8 6 = pieceM2S14N31Pair8_6 := by
  have a0 := startPack (subM2S14N31Pair8 6)
  have a2 := joinAt 0 2 2 rfl a0 spanM2S14N31Pair8_6_0
  have a5 := joinAt 2 3 5 rfl a2 spanM2S14N31Pair8_6_2
  have a10 := joinAt 5 5 10 rfl a5 spanM2S14N31Pair8_6_5
  have a17 := joinAt 10 7 17 rfl a10 spanM2S14N31Pair8_6_10
  have a24 := joinAt 17 7 24 rfl a17 spanM2S14N31Pair8_6_17
  have a32 := joinAt 24 8 32 rfl a24 spanM2S14N31Pair8_6_24
  exact (expandM2S14N31Pair8 6).trans a32

def pieceM2S14N31Pair8_7 : Packet := (plus blank partM2S14N31Pair8_7_0)

theorem eqM2S14N31Pair8_7 : chunkM2S14N31Pair8 7 = pieceM2S14N31Pair8_7 := by
  have a0 := startPack (subM2S14N31Pair8 7)
  have a32 := joinAt 0 32 32 rfl a0 spanM2S14N31Pair8_7_0
  exact (expandM2S14N31Pair8 7).trans a32

def pieceM2S14N31Pair8_8 : Packet := (plus (plus (plus (plus (plus (plus (plus blank partM2S14N31Pair8_8_0) partM2S14N31Pair8_8_2) partM2S14N31Pair8_8_4) partM2S14N31Pair8_8_7) partM2S14N31Pair8_8_10) partM2S14N31Pair8_8_16) partM2S14N31Pair8_8_19)

theorem eqM2S14N31Pair8_8 : chunkM2S14N31Pair8 8 = pieceM2S14N31Pair8_8 := by
  have a0 := startPack (subM2S14N31Pair8 8)
  have a2 := joinAt 0 2 2 rfl a0 spanM2S14N31Pair8_8_0
  have a4 := joinAt 2 2 4 rfl a2 spanM2S14N31Pair8_8_2
  have a7 := joinAt 4 3 7 rfl a4 spanM2S14N31Pair8_8_4
  have a10 := joinAt 7 3 10 rfl a7 spanM2S14N31Pair8_8_7
  have a16 := joinAt 10 6 16 rfl a10 spanM2S14N31Pair8_8_10
  have a19 := joinAt 16 3 19 rfl a16 spanM2S14N31Pair8_8_16
  have a32 := joinAt 19 13 32 rfl a19 spanM2S14N31Pair8_8_19
  exact (expandM2S14N31Pair8 8).trans a32

def pieceM2S14N31Pair8_9 : Packet := (plus (plus (plus (plus (plus (plus blank partM2S14N31Pair8_9_0) partM2S14N31Pair8_9_2) partM2S14N31Pair8_9_5) partM2S14N31Pair8_9_9) partM2S14N31Pair8_9_16) partM2S14N31Pair8_9_24)

theorem eqM2S14N31Pair8_9 : chunkM2S14N31Pair8 9 = pieceM2S14N31Pair8_9 := by
  have a0 := startPack (subM2S14N31Pair8 9)
  have a2 := joinAt 0 2 2 rfl a0 spanM2S14N31Pair8_9_0
  have a5 := joinAt 2 3 5 rfl a2 spanM2S14N31Pair8_9_2
  have a9 := joinAt 5 4 9 rfl a5 spanM2S14N31Pair8_9_5
  have a16 := joinAt 9 7 16 rfl a9 spanM2S14N31Pair8_9_9
  have a24 := joinAt 16 8 24 rfl a16 spanM2S14N31Pair8_9_16
  have a32 := joinAt 24 8 32 rfl a24 spanM2S14N31Pair8_9_24
  exact (expandM2S14N31Pair8 9).trans a32

def pieceM2S14N31Pair8_10 : Packet := (plus (plus (plus blank partM2S14N31Pair8_10_0) partM2S14N31Pair8_10_4) partM2S14N31Pair8_10_12)

theorem eqM2S14N31Pair8_10 : chunkM2S14N31Pair8 10 = pieceM2S14N31Pair8_10 := by
  have a0 := startPack (subM2S14N31Pair8 10)
  have a4 := joinAt 0 4 4 rfl a0 spanM2S14N31Pair8_10_0
  have a12 := joinAt 4 8 12 rfl a4 spanM2S14N31Pair8_10_4
  have a32 := joinAt 12 20 32 rfl a12 spanM2S14N31Pair8_10_12
  exact (expandM2S14N31Pair8 10).trans a32

def pieceM2S14N31Pair8_11 : Packet := (plus blank partM2S14N31Pair8_11_0)

theorem eqM2S14N31Pair8_11 : chunkM2S14N31Pair8 11 = pieceM2S14N31Pair8_11 := by
  have a0 := startPack (subM2S14N31Pair8 11)
  have a32 := joinAt 0 32 32 rfl a0 spanM2S14N31Pair8_11_0
  exact (expandM2S14N31Pair8 11).trans a32

def pieceM2S14N31Pair8_12 : Packet := (plus (plus (plus blank partM2S14N31Pair8_12_0) partM2S14N31Pair8_12_4) partM2S14N31Pair8_12_12)

theorem eqM2S14N31Pair8_12 : chunkM2S14N31Pair8 12 = pieceM2S14N31Pair8_12 := by
  have a0 := startPack (subM2S14N31Pair8 12)
  have a4 := joinAt 0 4 4 rfl a0 spanM2S14N31Pair8_12_0
  have a12 := joinAt 4 8 12 rfl a4 spanM2S14N31Pair8_12_4
  have a32 := joinAt 12 20 32 rfl a12 spanM2S14N31Pair8_12_12
  exact (expandM2S14N31Pair8 12).trans a32

def pieceM2S14N31Pair8_13 : Packet := (plus blank partM2S14N31Pair8_13_0)

theorem eqM2S14N31Pair8_13 : chunkM2S14N31Pair8 13 = pieceM2S14N31Pair8_13 := by
  have a0 := startPack (subM2S14N31Pair8 13)
  have a32 := joinAt 0 32 32 rfl a0 spanM2S14N31Pair8_13_0
  exact (expandM2S14N31Pair8 13).trans a32

def pieceM2S14N31Pair8_14 : Packet := (plus blank partM2S14N31Pair8_14_0)

theorem eqM2S14N31Pair8_14 : chunkM2S14N31Pair8 14 = pieceM2S14N31Pair8_14 := by
  have a0 := startPack (subM2S14N31Pair8 14)
  have a32 := joinAt 0 32 32 rfl a0 spanM2S14N31Pair8_14_0
  exact (expandM2S14N31Pair8 14).trans a32

def pieceM2S14N31Pair8_15 : Packet := (plus blank partM2S14N31Pair8_15_0)

theorem eqM2S14N31Pair8_15 : chunkM2S14N31Pair8 15 = pieceM2S14N31Pair8_15 := by
  have a0 := startPack (subM2S14N31Pair8 15)
  have a32 := joinAt 0 32 32 rfl a0 spanM2S14N31Pair8_15_0
  exact (expandM2S14N31Pair8 15).trans a32

def allM2S14N31Pair8 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus blank pieceM2S14N31Pair8_0) pieceM2S14N31Pair8_1) pieceM2S14N31Pair8_2) pieceM2S14N31Pair8_3) pieceM2S14N31Pair8_4) pieceM2S14N31Pair8_5) pieceM2S14N31Pair8_6) pieceM2S14N31Pair8_7) pieceM2S14N31Pair8_8) pieceM2S14N31Pair8_9) pieceM2S14N31Pair8_10) pieceM2S14N31Pair8_11) pieceM2S14N31Pair8_12) pieceM2S14N31Pair8_13) pieceM2S14N31Pair8_14) pieceM2S14N31Pair8_15)

theorem paidM2S14N31Pair8 {A : Mat 31} (h : Avoiding 1 13 A) :
    Nonpos (freq A 8 S2_8) allM2S14N31Pair8 := by
  have eq : combine chunkM2S14N31Pair8 16 = allM2S14N31Pair8 := by
    have a0 := startPack chunkM2S14N31Pair8
    have a1 := growAt 0 1 rfl a0 eqM2S14N31Pair8_0
    have a2 := growAt 1 2 rfl a1 eqM2S14N31Pair8_1
    have a3 := growAt 2 3 rfl a2 eqM2S14N31Pair8_2
    have a4 := growAt 3 4 rfl a3 eqM2S14N31Pair8_3
    have a5 := growAt 4 5 rfl a4 eqM2S14N31Pair8_4
    have a6 := growAt 5 6 rfl a5 eqM2S14N31Pair8_5
    have a7 := growAt 6 7 rfl a6 eqM2S14N31Pair8_6
    have a8 := growAt 7 8 rfl a7 eqM2S14N31Pair8_7
    have a9 := growAt 8 9 rfl a8 eqM2S14N31Pair8_8
    have a10 := growAt 9 10 rfl a9 eqM2S14N31Pair8_9
    have a11 := growAt 10 11 rfl a10 eqM2S14N31Pair8_10
    have a12 := growAt 11 12 rfl a11 eqM2S14N31Pair8_11
    have a13 := growAt 12 13 rfl a12 eqM2S14N31Pair8_12
    have a14 := growAt 13 14 rfl a13 eqM2S14N31Pair8_13
    have a15 := growAt 14 15 rfl a14 eqM2S14N31Pair8_14
    have a16 := growAt 15 16 rfl a15 eqM2S14N31Pair8_15
    exact a16
  rw [←eq]
  exact pairs_ok h (by decide) (by decide) V2_4 V2_5 V2_6 V2_7 (i:=8) (by decide) rowM2S14N31Pair8

end BookExtension.Flags
