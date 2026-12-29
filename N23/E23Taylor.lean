import Quadratic23
namespace Cover23.Newton
open Quad
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
private theorem a0 : Accurate 0 :=
  sound 0 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 0 0)) (.q .dbl 0 46)) (.q .pos 46 46)) (.q .pos 1 1)) (.q .dbl 1 47)) (.q .pos 47 47)) (fun _ => rfl) (by decide +kernel)
private theorem a1 : Accurate 1 :=
  sound 1 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 2 2)) (.q .dbl 2 46)) (.q .pos 46 46)) (.q .pos 3 3)) (.q .dbl 3 47)) (.q .pos 47 47)) (fun _ => rfl) (by decide +kernel)
private theorem a2 : Accurate 2 :=
  sound 2 (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 0 0)) (.l .dbl 0)) (.c .pos)) (.q .pos 1 1)) (fun _ => rfl) (by decide +kernel)
private theorem a3 : Accurate 3 :=
  sound 3 (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 28 28)) (.l .dbl 28)) (.c .pos)) (.q .pos 29 29)) (fun _ => rfl) (by decide +kernel)
private theorem a4 : Accurate 4 :=
  sound 4 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 2 2)) (.q .dbl 2 48)) (.q .pos 48 48)) (.q .pos 3 3)) (.q .dbl 3 49)) (.q .pos 49 49)) (fun _ => rfl) (by decide +kernel)
private theorem a5 : Accurate 5 :=
  sound 5 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 4 4)) (.q .dbl 4 48)) (.q .pos 48 48)) (.q .pos 5 5)) (.q .dbl 5 49)) (.q .pos 49 49)) (fun _ => rfl) (by decide +kernel)
private theorem a6 : Accurate 6 :=
  sound 6 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 4 4)) (.q .dbl 4 50)) (.q .pos 50 50)) (.q .pos 5 5)) (.q .dbl 5 51)) (.q .pos 51 51)) (fun _ => rfl) (by decide +kernel)
private theorem a7 : Accurate 7 :=
  sound 7 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 6 6)) (.q .dbl 6 50)) (.q .pos 50 50)) (.q .pos 7 7)) (.q .dbl 7 51)) (.q .pos 51 51)) (fun _ => rfl) (by decide +kernel)
private theorem a8 : Accurate 8 :=
  sound 8 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 6 6)) (.q .dbl 6 52)) (.q .pos 52 52)) (.q .pos 7 7)) (.q .dbl 7 53)) (.q .pos 53 53)) (fun _ => rfl) (by decide +kernel)
private theorem a9 : Accurate 9 :=
  sound 9 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 8 8)) (.q .dbl 8 52)) (.q .pos 52 52)) (.q .pos 9 9)) (.q .dbl 9 53)) (.q .pos 53 53)) (fun _ => rfl) (by decide +kernel)
private theorem a10 : Accurate 10 :=
  sound 10 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 8 8)) (.q .dbl 8 54)) (.q .pos 54 54)) (.q .pos 9 9)) (.q .dbl 9 55)) (.q .pos 55 55)) (fun _ => rfl) (by decide +kernel)
private theorem a11 : Accurate 11 :=
  sound 11 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 10 10)) (.q .dbl 10 54)) (.q .pos 54 54)) (.q .pos 11 11)) (.q .dbl 11 55)) (.q .pos 55 55)) (fun _ => rfl) (by decide +kernel)
private theorem a12 : Accurate 12 :=
  sound 12 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 10 10)) (.q .dbl 10 56)) (.q .pos 56 56)) (.q .pos 11 11)) (.q .dbl 11 57)) (.q .pos 57 57)) (fun _ => rfl) (by decide +kernel)
private theorem a13 : Accurate 13 :=
  sound 13 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 12 12)) (.q .dbl 12 56)) (.q .pos 56 56)) (.q .pos 13 13)) (.q .dbl 13 57)) (.q .pos 57 57)) (fun _ => rfl) (by decide +kernel)
private theorem a14 : Accurate 14 :=
  sound 14 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 12 12)) (.q .dbl 12 58)) (.q .pos 58 58)) (.q .pos 13 13)) (.q .dbl 13 59)) (.q .pos 59 59)) (fun _ => rfl) (by decide +kernel)
private theorem a15 : Accurate 15 :=
  sound 15 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 14 14)) (.q .dbl 14 58)) (.q .pos 58 58)) (.q .pos 15 15)) (.q .dbl 15 59)) (.q .pos 59 59)) (fun _ => rfl) (by decide +kernel)
private theorem a16 : Accurate 16 :=
  sound 16 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 14 14)) (.q .dbl 14 60)) (.q .pos 60 60)) (.q .pos 15 15)) (.q .dbl 15 61)) (.q .pos 61 61)) (fun _ => rfl) (by decide +kernel)
private theorem a17 : Accurate 17 :=
  sound 17 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 16 16)) (.q .dbl 16 60)) (.q .pos 60 60)) (.q .pos 17 17)) (.q .dbl 17 61)) (.q .pos 61 61)) (fun _ => rfl) (by decide +kernel)
private theorem a18 : Accurate 18 :=
  sound 18 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 16 16)) (.q .dbl 16 62)) (.q .pos 62 62)) (.q .pos 17 17)) (.q .dbl 17 63)) (.q .pos 63 63)) (fun _ => rfl) (by decide +kernel)
private theorem a19 : Accurate 19 :=
  sound 19 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 18 18)) (.q .dbl 18 62)) (.q .pos 62 62)) (.q .pos 19 19)) (.q .dbl 19 63)) (.q .pos 63 63)) (fun _ => rfl) (by decide +kernel)
private theorem a20 : Accurate 20 :=
  sound 20 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 18 18)) (.q .dbl 18 64)) (.q .pos 64 64)) (.q .pos 19 19)) (.q .dbl 19 65)) (.q .pos 65 65)) (fun _ => rfl) (by decide +kernel)
private theorem a21 : Accurate 21 :=
  sound 21 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 20 20)) (.q .dbl 20 64)) (.q .pos 64 64)) (.q .pos 21 21)) (.q .dbl 21 65)) (.q .pos 65 65)) (fun _ => rfl) (by decide +kernel)
private theorem a22 : Accurate 22 :=
  sound 22 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 20 20)) (.q .dbl 20 66)) (.q .pos 66 66)) (.q .pos 21 21)) (.q .dbl 21 67)) (.q .pos 67 67)) (fun _ => rfl) (by decide +kernel)
private theorem a23 : Accurate 23 :=
  sound 23 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 22 22)) (.q .dbl 22 66)) (.q .pos 66 66)) (.q .pos 23 23)) (.q .dbl 23 67)) (.q .pos 67 67)) (fun _ => rfl) (by decide +kernel)
private theorem a24 : Accurate 24 :=
  sound 24 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 22 22)) (.q .dbl 22 68)) (.q .pos 68 68)) (.q .pos 23 23)) (.q .dbl 23 69)) (.q .pos 69 69)) (fun _ => rfl) (by decide +kernel)
private theorem a25 : Accurate 25 :=
  sound 25 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 24 24)) (.q .dbl 24 68)) (.q .pos 68 68)) (.q .pos 25 25)) (.q .dbl 25 69)) (.q .pos 69 69)) (fun _ => rfl) (by decide +kernel)
private theorem a26 : Accurate 26 :=
  sound 26 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 24 24)) (.q .dbl 24 70)) (.q .pos 70 70)) (.q .pos 25 25)) (.q .dbl 25 71)) (.q .pos 71 71)) (fun _ => rfl) (by decide +kernel)
private theorem a27 : Accurate 27 :=
  sound 27 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 26 26)) (.q .dbl 26 70)) (.q .pos 70 70)) (.q .pos 27 27)) (.q .dbl 27 71)) (.q .pos 71 71)) (fun _ => rfl) (by decide +kernel)
private theorem a28 : Accurate 28 :=
  sound 28 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 26 26)) (.q .dbl 26 72)) (.q .pos 72 72)) (.q .pos 27 27)) (.q .dbl 27 73)) (.q .pos 73 73)) (fun _ => rfl) (by decide +kernel)
private theorem a29 : Accurate 29 :=
  sound 29 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 28 28)) (.q .dbl 28 72)) (.q .pos 72 72)) (.q .pos 29 29)) (.q .dbl 29 73)) (.q .pos 73 73)) (fun _ => rfl) (by decide +kernel)
private theorem a30 : Accurate 30 :=
  sound 30 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 0 0)) (.q .dbl 0 74)) (.q .pos 74 74)) (.q .pos 1 1)) (.q .dbl 1 75)) (.q .pos 75 75)) (fun _ => rfl) (by decide +kernel)
private theorem a31 : Accurate 31 :=
  sound 31 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 30 30)) (.q .dbl 30 74)) (.q .pos 74 74)) (.q .pos 31 31)) (.q .dbl 31 75)) (.q .pos 75 75)) (fun _ => rfl) (by decide +kernel)
private theorem a32 : Accurate 32 :=
  sound 32 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 42 42)) (.q .dbl 42 74)) (.q .pos 74 74)) (.q .pos 43 43)) (.q .dbl 43 75)) (.q .pos 75 75)) (fun _ => rfl) (by decide +kernel)
private theorem a33 : Accurate 33 :=
  sound 33 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 2 2)) (.q .dbl 2 76)) (.q .pos 76 76)) (.q .pos 3 3)) (.q .dbl 3 77)) (.q .pos 77 77)) (fun _ => rfl) (by decide +kernel)
private theorem a34 : Accurate 34 :=
  sound 34 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 4 4)) (.q .dbl 4 76)) (.q .pos 76 76)) (.q .pos 5 5)) (.q .dbl 5 77)) (.q .pos 77 77)) (fun _ => rfl) (by decide +kernel)
private theorem a35 : Accurate 35 :=
  sound 35 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 30 30)) (.q .dbl 30 76)) (.q .pos 76 76)) (.q .pos 31 31)) (.q .dbl 31 77)) (.q .pos 77 77)) (fun _ => rfl) (by decide +kernel)
private theorem a36 : Accurate 36 :=
  sound 36 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 6 6)) (.q .dbl 6 78)) (.q .pos 78 78)) (.q .pos 7 7)) (.q .dbl 7 79)) (.q .pos 79 79)) (fun _ => rfl) (by decide +kernel)
private theorem a37 : Accurate 37 :=
  sound 37 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 30 30)) (.q .dbl 30 78)) (.q .pos 78 78)) (.q .pos 31 31)) (.q .dbl 31 79)) (.q .pos 79 79)) (fun _ => rfl) (by decide +kernel)
private theorem a38 : Accurate 38 :=
  sound 38 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 32 32)) (.q .dbl 32 78)) (.q .pos 78 78)) (.q .pos 33 33)) (.q .dbl 33 79)) (.q .pos 79 79)) (fun _ => rfl) (by decide +kernel)
private theorem a39 : Accurate 39 :=
  sound 39 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 8 8)) (.q .dbl 8 80)) (.q .pos 80 80)) (.q .pos 9 9)) (.q .dbl 9 81)) (.q .pos 81 81)) (fun _ => rfl) (by decide +kernel)
private theorem a40 : Accurate 40 :=
  sound 40 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 10 10)) (.q .dbl 10 80)) (.q .pos 80 80)) (.q .pos 11 11)) (.q .dbl 11 81)) (.q .pos 81 81)) (fun _ => rfl) (by decide +kernel)
private theorem a41 : Accurate 41 :=
  sound 41 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 32 32)) (.q .dbl 32 80)) (.q .pos 80 80)) (.q .pos 33 33)) (.q .dbl 33 81)) (.q .pos 81 81)) (fun _ => rfl) (by decide +kernel)
private theorem a42 : Accurate 42 :=
  sound 42 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 10 10)) (.q .dbl 10 82)) (.q .pos 82 82)) (.q .pos 11 11)) (.q .dbl 11 83)) (.q .pos 83 83)) (fun _ => rfl) (by decide +kernel)
private theorem a43 : Accurate 43 :=
  sound 43 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 32 32)) (.q .dbl 32 82)) (.q .pos 82 82)) (.q .pos 33 33)) (.q .dbl 33 83)) (.q .pos 83 83)) (fun _ => rfl) (by decide +kernel)
private theorem a44 : Accurate 44 :=
  sound 44 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 34 34)) (.q .dbl 34 82)) (.q .pos 82 82)) (.q .pos 35 35)) (.q .dbl 35 83)) (.q .pos 83 83)) (fun _ => rfl) (by decide +kernel)
private theorem a45 : Accurate 45 :=
  sound 45 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 12 12)) (.q .dbl 12 84)) (.q .pos 84 84)) (.q .pos 13 13)) (.q .dbl 13 85)) (.q .pos 85 85)) (fun _ => rfl) (by decide +kernel)
private theorem a46 : Accurate 46 :=
  sound 46 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 14 14)) (.q .dbl 14 84)) (.q .pos 84 84)) (.q .pos 15 15)) (.q .dbl 15 85)) (.q .pos 85 85)) (fun _ => rfl) (by decide +kernel)
private theorem a47 : Accurate 47 :=
  sound 47 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 34 34)) (.q .dbl 34 84)) (.q .pos 84 84)) (.q .pos 35 35)) (.q .dbl 35 85)) (.q .pos 85 85)) (fun _ => rfl) (by decide +kernel)
private theorem a48 : Accurate 48 :=
  sound 48 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 14 14)) (.q .dbl 14 86)) (.q .pos 86 86)) (.q .pos 15 15)) (.q .dbl 15 87)) (.q .pos 87 87)) (fun _ => rfl) (by decide +kernel)
private theorem a49 : Accurate 49 :=
  sound 49 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 16 16)) (.q .dbl 16 86)) (.q .pos 86 86)) (.q .pos 17 17)) (.q .dbl 17 87)) (.q .pos 87 87)) (fun _ => rfl) (by decide +kernel)
private theorem a50 : Accurate 50 :=
  sound 50 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 36 36)) (.q .dbl 36 86)) (.q .pos 86 86)) (.q .pos 37 37)) (.q .dbl 37 87)) (.q .pos 87 87)) (fun _ => rfl) (by decide +kernel)
private theorem a51 : Accurate 51 :=
  sound 51 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 14 14)) (.q .dbl 14 88)) (.q .pos 88 88)) (.q .pos 15 15)) (.q .dbl 15 89)) (.q .pos 89 89)) (fun _ => rfl) (by decide +kernel)
private theorem a52 : Accurate 52 :=
  sound 52 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 34 34)) (.q .dbl 34 88)) (.q .pos 88 88)) (.q .pos 35 35)) (.q .dbl 35 89)) (.q .pos 89 89)) (fun _ => rfl) (by decide +kernel)
private theorem a53 : Accurate 53 :=
  sound 53 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 36 36)) (.q .dbl 36 88)) (.q .pos 88 88)) (.q .pos 37 37)) (.q .dbl 37 89)) (.q .pos 89 89)) (fun _ => rfl) (by decide +kernel)
private theorem a54 : Accurate 54 :=
  sound 54 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 16 16)) (.q .dbl 16 90)) (.q .pos 90 90)) (.q .pos 17 17)) (.q .dbl 17 91)) (.q .pos 91 91)) (fun _ => rfl) (by decide +kernel)
private theorem a55 : Accurate 55 :=
  sound 55 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 18 18)) (.q .dbl 18 90)) (.q .pos 90 90)) (.q .pos 19 19)) (.q .dbl 19 91)) (.q .pos 91 91)) (fun _ => rfl) (by decide +kernel)
private theorem a56 : Accurate 56 :=
  sound 56 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 36 36)) (.q .dbl 36 90)) (.q .pos 90 90)) (.q .pos 37 37)) (.q .dbl 37 91)) (.q .pos 91 91)) (fun _ => rfl) (by decide +kernel)
private theorem a57 : Accurate 57 :=
  sound 57 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 18 18)) (.q .dbl 18 92)) (.q .pos 92 92)) (.q .pos 19 19)) (.q .dbl 19 93)) (.q .pos 93 93)) (fun _ => rfl) (by decide +kernel)
private theorem a58 : Accurate 58 :=
  sound 58 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 20 20)) (.q .dbl 20 92)) (.q .pos 92 92)) (.q .pos 21 21)) (.q .dbl 21 93)) (.q .pos 93 93)) (fun _ => rfl) (by decide +kernel)
private theorem a59 : Accurate 59 :=
  sound 59 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 38 38)) (.q .dbl 38 92)) (.q .pos 92 92)) (.q .pos 39 39)) (.q .dbl 39 93)) (.q .pos 93 93)) (fun _ => rfl) (by decide +kernel)
private theorem a60 : Accurate 60 :=
  sound 60 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 18 18)) (.q .dbl 18 94)) (.q .pos 94 94)) (.q .pos 19 19)) (.q .dbl 19 95)) (.q .pos 95 95)) (fun _ => rfl) (by decide +kernel)
private theorem a61 : Accurate 61 :=
  sound 61 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 36 36)) (.q .dbl 36 94)) (.q .pos 94 94)) (.q .pos 37 37)) (.q .dbl 37 95)) (.q .pos 95 95)) (fun _ => rfl) (by decide +kernel)
private theorem a62 : Accurate 62 :=
  sound 62 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 38 38)) (.q .dbl 38 94)) (.q .pos 94 94)) (.q .pos 39 39)) (.q .dbl 39 95)) (.q .pos 95 95)) (fun _ => rfl) (by decide +kernel)
private theorem a63 : Accurate 63 :=
  sound 63 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 20 20)) (.q .dbl 20 96)) (.q .pos 96 96)) (.q .pos 21 21)) (.q .dbl 21 97)) (.q .pos 97 97)) (fun _ => rfl) (by decide +kernel)
private theorem a64 : Accurate 64 :=
  sound 64 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 22 22)) (.q .dbl 22 96)) (.q .pos 96 96)) (.q .pos 23 23)) (.q .dbl 23 97)) (.q .pos 97 97)) (fun _ => rfl) (by decide +kernel)
private theorem a65 : Accurate 65 :=
  sound 65 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 38 38)) (.q .dbl 38 96)) (.q .pos 96 96)) (.q .pos 39 39)) (.q .dbl 39 97)) (.q .pos 97 97)) (fun _ => rfl) (by decide +kernel)
private theorem a66 : Accurate 66 :=
  sound 66 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 22 22)) (.q .dbl 22 98)) (.q .pos 98 98)) (.q .pos 23 23)) (.q .dbl 23 99)) (.q .pos 99 99)) (fun _ => rfl) (by decide +kernel)
private theorem a67 : Accurate 67 :=
  sound 67 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 24 24)) (.q .dbl 24 98)) (.q .pos 98 98)) (.q .pos 25 25)) (.q .dbl 25 99)) (.q .pos 99 99)) (fun _ => rfl) (by decide +kernel)
private theorem a68 : Accurate 68 :=
  sound 68 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 40 40)) (.q .dbl 40 98)) (.q .pos 98 98)) (.q .pos 41 41)) (.q .dbl 41 99)) (.q .pos 99 99)) (fun _ => rfl) (by decide +kernel)
private theorem a69 : Accurate 69 :=
  sound 69 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 22 22)) (.q .dbl 22 100)) (.q .pos 100 100)) (.q .pos 23 23)) (.q .dbl 23 101)) (.q .pos 101 101)) (fun _ => rfl) (by decide +kernel)
private theorem a70 : Accurate 70 :=
  sound 70 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 38 38)) (.q .dbl 38 100)) (.q .pos 100 100)) (.q .pos 39 39)) (.q .dbl 39 101)) (.q .pos 101 101)) (fun _ => rfl) (by decide +kernel)
private theorem a71 : Accurate 71 :=
  sound 71 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 40 40)) (.q .dbl 40 100)) (.q .pos 100 100)) (.q .pos 41 41)) (.q .dbl 41 101)) (.q .pos 101 101)) (fun _ => rfl) (by decide +kernel)
private theorem a72 : Accurate 72 :=
  sound 72 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 26 26)) (.q .dbl 26 102)) (.q .pos 102 102)) (.q .pos 27 27)) (.q .dbl 27 103)) (.q .pos 103 103)) (fun _ => rfl) (by decide +kernel)
private theorem a73 : Accurate 73 :=
  sound 73 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 28 28)) (.q .dbl 28 102)) (.q .pos 102 102)) (.q .pos 29 29)) (.q .dbl 29 103)) (.q .pos 103 103)) (fun _ => rfl) (by decide +kernel)
private theorem a74 : Accurate 74 :=
  sound 74 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 42 42)) (.q .dbl 42 102)) (.q .pos 102 102)) (.q .pos 43 43)) (.q .dbl 43 103)) (.q .pos 103 103)) (fun _ => rfl) (by decide +kernel)
private theorem a75 : Accurate 75 :=
  sound 75 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 26 26)) (.q .dbl 26 104)) (.q .pos 104 104)) (.q .pos 27 27)) (.q .dbl 27 105)) (.q .pos 105 105)) (fun _ => rfl) (by decide +kernel)
private theorem a76 : Accurate 76 :=
  sound 76 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 40 40)) (.q .dbl 40 104)) (.q .pos 104 104)) (.q .pos 41 41)) (.q .dbl 41 105)) (.q .pos 105 105)) (fun _ => rfl) (by decide +kernel)
private theorem a77 : Accurate 77 :=
  sound 77 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 42 42)) (.q .dbl 42 104)) (.q .pos 104 104)) (.q .pos 43 43)) (.q .dbl 43 105)) (.q .pos 105 105)) (fun _ => rfl) (by decide +kernel)
private theorem a78 : Accurate 78 :=
  sound 78 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 30 30)) (.q .dbl 30 106)) (.q .pos 106 106)) (.q .pos 31 31)) (.q .dbl 31 107)) (.q .pos 107 107)) (fun _ => rfl) (by decide +kernel)
private theorem a79 : Accurate 79 :=
  sound 79 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 32 32)) (.q .dbl 32 106)) (.q .pos 106 106)) (.q .pos 33 33)) (.q .dbl 33 107)) (.q .pos 107 107)) (fun _ => rfl) (by decide +kernel)
private theorem a80 : Accurate 80 :=
  sound 80 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 44 44)) (.q .dbl 44 106)) (.q .pos 106 106)) (.q .pos 45 45)) (.q .dbl 45 107)) (.q .pos 107 107)) (fun _ => rfl) (by decide +kernel)
private theorem a81 : Accurate 81 :=
  sound 81 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 30 30)) (.q .dbl 30 108)) (.q .pos 108 108)) (.q .pos 31 31)) (.q .dbl 31 109)) (.q .pos 109 109)) (fun _ => rfl) (by decide +kernel)
private theorem a82 : Accurate 82 :=
  sound 82 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 42 42)) (.q .dbl 42 108)) (.q .pos 108 108)) (.q .pos 43 43)) (.q .dbl 43 109)) (.q .pos 109 109)) (fun _ => rfl) (by decide +kernel)
private theorem a83 : Accurate 83 :=
  sound 83 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 44 44)) (.q .dbl 44 108)) (.q .pos 108 108)) (.q .pos 45 45)) (.q .dbl 45 109)) (.q .pos 109 109)) (fun _ => rfl) (by decide +kernel)
private theorem a84 : Accurate 84 :=
  sound 84 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 32 32)) (.q .dbl 32 110)) (.q .pos 110 110)) (.q .pos 33 33)) (.q .dbl 33 111)) (.q .pos 111 111)) (fun _ => rfl) (by decide +kernel)
private theorem a85 : Accurate 85 :=
  sound 85 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 34 34)) (.q .dbl 34 110)) (.q .pos 110 110)) (.q .pos 35 35)) (.q .dbl 35 111)) (.q .pos 111 111)) (fun _ => rfl) (by decide +kernel)
private theorem a86 : Accurate 86 :=
  sound 86 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 44 44)) (.q .dbl 44 110)) (.q .pos 110 110)) (.q .pos 45 45)) (.q .dbl 45 111)) (.q .pos 111 111)) (fun _ => rfl) (by decide +kernel)
private theorem a87 : Accurate 87 :=
  sound 87 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 34 34)) (.q .dbl 34 112)) (.q .pos 112 112)) (.q .pos 35 35)) (.q .dbl 35 113)) (.q .pos 113 113)) (fun _ => rfl) (by decide +kernel)
private theorem a88 : Accurate 88 :=
  sound 88 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 36 36)) (.q .dbl 36 112)) (.q .pos 112 112)) (.q .pos 37 37)) (.q .dbl 37 113)) (.q .pos 113 113)) (fun _ => rfl) (by decide +kernel)
private theorem a89 : Accurate 89 :=
  sound 89 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 44 44)) (.q .dbl 44 112)) (.q .pos 112 112)) (.q .pos 45 45)) (.q .dbl 45 113)) (.q .pos 113 113)) (fun _ => rfl) (by decide +kernel)
private theorem a90 : Accurate 90 :=
  sound 90 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 36 36)) (.q .dbl 36 114)) (.q .pos 114 114)) (.q .pos 37 37)) (.q .dbl 37 115)) (.q .pos 115 115)) (fun _ => rfl) (by decide +kernel)
private theorem a91 : Accurate 91 :=
  sound 91 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 38 38)) (.q .dbl 38 114)) (.q .pos 114 114)) (.q .pos 39 39)) (.q .dbl 39 115)) (.q .pos 115 115)) (fun _ => rfl) (by decide +kernel)
private theorem a92 : Accurate 92 :=
  sound 92 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 44 44)) (.q .dbl 44 114)) (.q .pos 114 114)) (.q .pos 45 45)) (.q .dbl 45 115)) (.q .pos 115 115)) (fun _ => rfl) (by decide +kernel)
private theorem a93 : Accurate 93 :=
  sound 93 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 38 38)) (.q .dbl 38 116)) (.q .pos 116 116)) (.q .pos 39 39)) (.q .dbl 39 117)) (.q .pos 117 117)) (fun _ => rfl) (by decide +kernel)
private theorem a94 : Accurate 94 :=
  sound 94 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 40 40)) (.q .dbl 40 116)) (.q .pos 116 116)) (.q .pos 41 41)) (.q .dbl 41 117)) (.q .pos 117 117)) (fun _ => rfl) (by decide +kernel)
private theorem a95 : Accurate 95 :=
  sound 95 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 44 44)) (.q .dbl 44 116)) (.q .pos 116 116)) (.q .pos 45 45)) (.q .dbl 45 117)) (.q .pos 117 117)) (fun _ => rfl) (by decide +kernel)
private theorem a96 : Accurate 96 :=
  sound 96 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 40 40)) (.q .dbl 40 118)) (.q .pos 118 118)) (.q .pos 41 41)) (.q .dbl 41 119)) (.q .pos 119 119)) (fun _ => rfl) (by decide +kernel)
private theorem a97 : Accurate 97 :=
  sound 97 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 42 42)) (.q .dbl 42 118)) (.q .pos 118 118)) (.q .pos 43 43)) (.q .dbl 43 119)) (.q .pos 119 119)) (fun _ => rfl) (by decide +kernel)
private theorem a98 : Accurate 98 :=
  sound 98 (.add (.add (.add (.add (.add (.add (.single (.l .neg 120)) (.q .pos 44 44)) (.q .dbl 44 118)) (.q .pos 118 118)) (.q .pos 45 45)) (.q .dbl 45 119)) (.q .pos 119 119)) (fun _ => rfl) (by decide +kernel)
private theorem a99 : Accurate 99 :=
  sound 99 (.add (.add (.single (.c .neg)) (.q .pos 46 46)) (.q .pos 47 47)) (fun _ => rfl) (by decide +kernel)
private theorem a100 : Accurate 100 :=
  sound 100 (.add (.add (.single (.c .neg)) (.q .pos 48 48)) (.q .pos 49 49)) (fun _ => rfl) (by decide +kernel)
private theorem a101 : Accurate 101 :=
  sound 101 (.add (.add (.single (.c .neg)) (.q .pos 50 50)) (.q .pos 51 51)) (fun _ => rfl) (by decide +kernel)
private theorem a102 : Accurate 102 :=
  sound 102 (.add (.add (.single (.c .neg)) (.q .pos 52 52)) (.q .pos 53 53)) (fun _ => rfl) (by decide +kernel)
private theorem a103 : Accurate 103 :=
  sound 103 (.add (.add (.single (.c .neg)) (.q .pos 54 54)) (.q .pos 55 55)) (fun _ => rfl) (by decide +kernel)
private theorem a104 : Accurate 104 :=
  sound 104 (.add (.add (.single (.c .neg)) (.q .pos 56 56)) (.q .pos 57 57)) (fun _ => rfl) (by decide +kernel)
private theorem a105 : Accurate 105 :=
  sound 105 (.add (.add (.single (.c .neg)) (.q .pos 58 58)) (.q .pos 59 59)) (fun _ => rfl) (by decide +kernel)
private theorem a106 : Accurate 106 :=
  sound 106 (.add (.add (.single (.c .neg)) (.q .pos 60 60)) (.q .pos 61 61)) (fun _ => rfl) (by decide +kernel)
private theorem a107 : Accurate 107 :=
  sound 107 (.add (.add (.single (.c .neg)) (.q .pos 62 62)) (.q .pos 63 63)) (fun _ => rfl) (by decide +kernel)
private theorem a108 : Accurate 108 :=
  sound 108 (.add (.add (.single (.c .neg)) (.q .pos 64 64)) (.q .pos 65 65)) (fun _ => rfl) (by decide +kernel)
private theorem a109 : Accurate 109 :=
  sound 109 (.add (.add (.single (.c .neg)) (.q .pos 66 66)) (.q .pos 67 67)) (fun _ => rfl) (by decide +kernel)
private theorem a110 : Accurate 110 :=
  sound 110 (.add (.add (.single (.c .neg)) (.q .pos 68 68)) (.q .pos 69 69)) (fun _ => rfl) (by decide +kernel)
private theorem a111 : Accurate 111 :=
  sound 111 (.add (.add (.single (.c .neg)) (.q .pos 70 70)) (.q .pos 71 71)) (fun _ => rfl) (by decide +kernel)
private theorem a112 : Accurate 112 :=
  sound 112 (.add (.add (.single (.c .neg)) (.q .pos 72 72)) (.q .pos 73 73)) (fun _ => rfl) (by decide +kernel)
private theorem a113 : Accurate 113 :=
  sound 113 (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.single (.l .pos 121)) (.l .pos 122)) (.l .pos 123)) (.l .pos 124)) (.l .pos 125)) (.l .pos 126)) (.l .pos 127)) (.l .pos 128)) (.l .pos 129)) (.l .pos 130)) (.l .pos 131)) (.l .pos 132)) (.l .pos 133)) (.l .pos 134)) (.l .pos 135)) (.l .pos 136)) (.l .pos 137)) (.l .pos 138)) (.l .pos 139)) (.l .pos 140)) (.l .pos 141)) (.l .pos 142)) (.l .pos 143)) (.l .pos 144)) (.l .pos 145)) (.l .pos 146)) (.l .pos 147)) (.l .pos 148)) (.l .pos 149)) (.l .pos 150)) (.l .pos 151)) (.l .pos 152)) (.l .pos 153)) (.l .pos 154)) (.l .pos 155)) (.l .pos 156)) (.l .pos 157)) (.l .pos 158)) (.l .pos 159)) (.l .pos 160)) (.l .pos 161)) (.l .pos 162)) (.l .pos 163)) (.l .pos 164)) (.l .pos 165)) (.l .pos 166)) (.l .pos 167)) (.l .pos 168)) (.l .pos 169)) (.l .pos 170)) (.l .pos 171)) (.l .pos 172)) (.l .pos 173)) (.l .pos 174)) (.l .pos 175)) (.l .pos 176)) (.l .pos 177)) (.l .pos 178)) (.l .pos 179)) (.l .pos 180)) (.l .pos 181)) (.l .pos 182)) (.l .pos 183)) (.l .pos 184)) (.l .pos 185)) (.l .pos 186)) (.l .pos 187)) (.l .pos 188)) (.l .pos 189)) (.l .pos 190)) (.l .pos 191)) (.l .pos 192)) (.l .pos 193)) (.l .pos 194)) (.l .pos 195)) (.l .pos 196)) (.l .pos 197)) (.l .pos 198)) (.l .pos 199)) (.l .pos 200)) (.l .pos 201)) (.l .pos 202)) (.l .pos 203)) (.l .pos 204)) (.l .pos 205)) (.l .pos 206)) (.l .pos 207)) (.l .pos 208)) (.l .pos 209)) (.l .pos 210)) (.l .pos 211)) (.l .pos 212)) (.l .pos 213)) (.l .pos 214)) (.l .pos 215)) (.l .pos 216)) (.l .pos 217)) (.l .pos 218)) (.l .pos 219)) (.c .neg)) (fun _ => rfl) (by decide +kernel)
private theorem a114 : Accurate 114 :=
  sound 114 (.add (.add (.add (.add (.add (.single (.q .pos 0 121)) (.q .neg 46 121)) (.q .pos 0 123)) (.l .neg 123)) (.q .pos 0 151)) (.q .neg 74 151)) (fun _ => rfl) (by decide +kernel)
private theorem a115 : Accurate 115 :=
  sound 115 (.add (.add (.add (.add (.single (.q .pos 1 121)) (.q .neg 47 121)) (.q .pos 1 123)) (.q .pos 1 151)) (.q .neg 75 151)) (fun _ => rfl) (by decide +kernel)
private theorem a116 : Accurate 116 :=
  sound 116 (.add (.add (.add (.add (.add (.single (.q .pos 2 122)) (.q .neg 46 122)) (.q .pos 2 125)) (.q .neg 48 125)) (.q .pos 2 154)) (.q .neg 76 154)) (fun _ => rfl) (by decide +kernel)
private theorem a117 : Accurate 117 :=
  sound 117 (.add (.add (.add (.add (.add (.single (.q .pos 3 122)) (.q .neg 47 122)) (.q .pos 3 125)) (.q .neg 49 125)) (.q .pos 3 154)) (.q .neg 77 154)) (fun _ => rfl) (by decide +kernel)
private theorem a118 : Accurate 118 :=
  sound 118 (.add (.add (.add (.add (.add (.single (.q .pos 4 126)) (.q .neg 48 126)) (.q .pos 4 127)) (.q .neg 50 127)) (.q .pos 4 155)) (.q .neg 76 155)) (fun _ => rfl) (by decide +kernel)
private theorem a119 : Accurate 119 :=
  sound 119 (.add (.add (.add (.add (.add (.single (.q .pos 5 126)) (.q .neg 49 126)) (.q .pos 5 127)) (.q .neg 51 127)) (.q .pos 5 155)) (.q .neg 77 155)) (fun _ => rfl) (by decide +kernel)
private theorem a120 : Accurate 120 :=
  sound 120 (.add (.add (.add (.add (.add (.single (.q .pos 6 128)) (.q .neg 50 128)) (.q .pos 6 129)) (.q .neg 52 129)) (.q .pos 6 157)) (.q .neg 78 157)) (fun _ => rfl) (by decide +kernel)
private theorem a121 : Accurate 121 :=
  sound 121 (.add (.add (.add (.add (.add (.single (.q .pos 7 128)) (.q .neg 51 128)) (.q .pos 7 129)) (.q .neg 53 129)) (.q .pos 7 157)) (.q .neg 79 157)) (fun _ => rfl) (by decide +kernel)
private theorem a122 : Accurate 122 :=
  sound 122 (.add (.add (.add (.add (.add (.single (.q .pos 8 130)) (.q .neg 52 130)) (.q .pos 8 131)) (.q .neg 54 131)) (.q .pos 8 160)) (.q .neg 80 160)) (fun _ => rfl) (by decide +kernel)
private theorem a123 : Accurate 123 :=
  sound 123 (.add (.add (.add (.add (.add (.single (.q .pos 9 130)) (.q .neg 53 130)) (.q .pos 9 131)) (.q .neg 55 131)) (.q .pos 9 160)) (.q .neg 81 160)) (fun _ => rfl) (by decide +kernel)
private theorem a124 : Accurate 124 :=
  sound 124 (.add (.add (.add (.add (.add (.add (.add (.single (.q .pos 10 132)) (.q .neg 54 132)) (.q .pos 10 133)) (.q .neg 56 133)) (.q .pos 10 161)) (.q .neg 80 161)) (.q .pos 10 163)) (.q .neg 82 163)) (fun _ => rfl) (by decide +kernel)
private theorem a125 : Accurate 125 :=
  sound 125 (.add (.add (.add (.add (.add (.add (.add (.single (.q .pos 11 132)) (.q .neg 55 132)) (.q .pos 11 133)) (.q .neg 57 133)) (.q .pos 11 161)) (.q .neg 81 161)) (.q .pos 11 163)) (.q .neg 83 163)) (fun _ => rfl) (by decide +kernel)
private theorem a126 : Accurate 126 :=
  sound 126 (.add (.add (.add (.add (.add (.single (.q .pos 12 134)) (.q .neg 56 134)) (.q .pos 12 135)) (.q .neg 58 135)) (.q .pos 12 166)) (.q .neg 84 166)) (fun _ => rfl) (by decide +kernel)
private theorem a127 : Accurate 127 :=
  sound 127 (.add (.add (.add (.add (.add (.single (.q .pos 13 134)) (.q .neg 57 134)) (.q .pos 13 135)) (.q .neg 59 135)) (.q .pos 13 166)) (.q .neg 85 166)) (fun _ => rfl) (by decide +kernel)
private theorem a128 : Accurate 128 :=
  sound 128 (.add (.add (.add (.add (.add (.add (.add (.add (.add (.single (.q .pos 14 136)) (.q .neg 58 136)) (.q .pos 14 137)) (.q .neg 60 137)) (.q .pos 14 167)) (.q .neg 84 167)) (.q .pos 14 169)) (.q .neg 86 169)) (.q .pos 14 172)) (.q .neg 88 172)) (fun _ => rfl) (by decide +kernel)
private theorem a129 : Accurate 129 :=
  sound 129 (.add (.add (.add (.add (.add (.add (.add (.add (.add (.single (.q .pos 15 136)) (.q .neg 59 136)) (.q .pos 15 137)) (.q .neg 61 137)) (.q .pos 15 167)) (.q .neg 85 167)) (.q .pos 15 169)) (.q .neg 87 169)) (.q .pos 15 172)) (.q .neg 89 172)) (fun _ => rfl) (by decide +kernel)
private theorem a130 : Accurate 130 :=
  sound 130 (.add (.add (.add (.add (.add (.add (.add (.single (.q .pos 16 138)) (.q .neg 60 138)) (.q .pos 16 139)) (.q .neg 62 139)) (.q .pos 16 170)) (.q .neg 86 170)) (.q .pos 16 175)) (.q .neg 90 175)) (fun _ => rfl) (by decide +kernel)
private theorem a131 : Accurate 131 :=
  sound 131 (.add (.add (.add (.add (.add (.add (.add (.single (.q .pos 17 138)) (.q .neg 61 138)) (.q .pos 17 139)) (.q .neg 63 139)) (.q .pos 17 170)) (.q .neg 87 170)) (.q .pos 17 175)) (.q .neg 91 175)) (fun _ => rfl) (by decide +kernel)
private theorem a132 : Accurate 132 :=
  sound 132 (.add (.add (.add (.add (.add (.add (.add (.add (.add (.single (.q .pos 18 140)) (.q .neg 62 140)) (.q .pos 18 141)) (.q .neg 64 141)) (.q .pos 18 176)) (.q .neg 90 176)) (.q .pos 18 178)) (.q .neg 92 178)) (.q .pos 18 181)) (.q .neg 94 181)) (fun _ => rfl) (by decide +kernel)
private theorem a133 : Accurate 133 :=
  sound 133 (.add (.add (.add (.add (.add (.add (.add (.add (.add (.single (.q .pos 19 140)) (.q .neg 63 140)) (.q .pos 19 141)) (.q .neg 65 141)) (.q .pos 19 176)) (.q .neg 91 176)) (.q .pos 19 178)) (.q .neg 93 178)) (.q .pos 19 181)) (.q .neg 95 181)) (fun _ => rfl) (by decide +kernel)
private theorem a134 : Accurate 134 :=
  sound 134 (.add (.add (.add (.add (.add (.add (.add (.single (.q .pos 20 142)) (.q .neg 64 142)) (.q .pos 20 143)) (.q .neg 66 143)) (.q .pos 20 179)) (.q .neg 92 179)) (.q .pos 20 184)) (.q .neg 96 184)) (fun _ => rfl) (by decide +kernel)
private theorem a135 : Accurate 135 :=
  sound 135 (.add (.add (.add (.add (.add (.add (.add (.single (.q .pos 21 142)) (.q .neg 65 142)) (.q .pos 21 143)) (.q .neg 67 143)) (.q .pos 21 179)) (.q .neg 93 179)) (.q .pos 21 184)) (.q .neg 97 184)) (fun _ => rfl) (by decide +kernel)
private theorem a136 : Accurate 136 :=
  sound 136 (.add (.add (.add (.add (.add (.add (.add (.add (.add (.single (.q .pos 22 144)) (.q .neg 66 144)) (.q .pos 22 145)) (.q .neg 68 145)) (.q .pos 22 185)) (.q .neg 96 185)) (.q .pos 22 187)) (.q .neg 98 187)) (.q .pos 22 190)) (.q .neg 100 190)) (fun _ => rfl) (by decide +kernel)
private theorem a137 : Accurate 137 :=
  sound 137 (.add (.add (.add (.add (.add (.add (.add (.add (.add (.single (.q .pos 23 144)) (.q .neg 67 144)) (.q .pos 23 145)) (.q .neg 69 145)) (.q .pos 23 185)) (.q .neg 97 185)) (.q .pos 23 187)) (.q .neg 99 187)) (.q .pos 23 190)) (.q .neg 101 190)) (fun _ => rfl) (by decide +kernel)
private theorem a138 : Accurate 138 :=
  sound 138 (.add (.add (.add (.add (.add (.single (.q .pos 24 146)) (.q .neg 68 146)) (.q .pos 24 147)) (.q .neg 70 147)) (.q .pos 24 188)) (.q .neg 98 188)) (fun _ => rfl) (by decide +kernel)
private theorem a139 : Accurate 139 :=
  sound 139 (.add (.add (.add (.add (.add (.single (.q .pos 25 146)) (.q .neg 69 146)) (.q .pos 25 147)) (.q .neg 71 147)) (.q .pos 25 188)) (.q .neg 99 188)) (fun _ => rfl) (by decide +kernel)
private theorem a140 : Accurate 140 :=
  sound 140 (.add (.add (.add (.add (.add (.add (.add (.single (.q .pos 26 148)) (.q .neg 70 148)) (.q .pos 26 149)) (.q .neg 72 149)) (.q .pos 26 193)) (.q .neg 102 193)) (.q .pos 26 196)) (.q .neg 104 196)) (fun _ => rfl) (by decide +kernel)
private theorem a141 : Accurate 141 :=
  sound 141 (.add (.add (.add (.add (.add (.add (.add (.single (.q .pos 27 148)) (.q .neg 71 148)) (.q .pos 27 149)) (.q .neg 73 149)) (.q .pos 27 193)) (.q .neg 103 193)) (.q .pos 27 196)) (.q .neg 105 196)) (fun _ => rfl) (by decide +kernel)
private theorem a142 : Accurate 142 :=
  sound 142 (.add (.add (.add (.add (.add (.single (.q .pos 28 124)) (.l .neg 124)) (.q .pos 28 150)) (.q .neg 72 150)) (.q .pos 28 194)) (.q .neg 102 194)) (fun _ => rfl) (by decide +kernel)
private theorem a143 : Accurate 143 :=
  sound 143 (.add (.add (.add (.add (.single (.q .pos 29 124)) (.q .pos 29 150)) (.q .neg 73 150)) (.q .pos 29 194)) (.q .neg 103 194)) (fun _ => rfl) (by decide +kernel)
private theorem a144 : Accurate 144 :=
  sound 144 (.add (.add (.add (.add (.add (.add (.add (.add (.add (.single (.q .pos 30 152)) (.q .neg 74 152)) (.q .pos 30 156)) (.q .neg 76 156)) (.q .pos 30 158)) (.q .neg 78 158)) (.q .pos 30 199)) (.q .neg 106 199)) (.q .pos 30 202)) (.q .neg 108 202)) (fun _ => rfl) (by decide +kernel)
private theorem a145 : Accurate 145 :=
  sound 145 (.add (.add (.add (.add (.add (.add (.add (.add (.add (.single (.q .pos 31 152)) (.q .neg 75 152)) (.q .pos 31 156)) (.q .neg 77 156)) (.q .pos 31 158)) (.q .neg 79 158)) (.q .pos 31 199)) (.q .neg 107 199)) (.q .pos 31 202)) (.q .neg 109 202)) (fun _ => rfl) (by decide +kernel)
private theorem a146 : Accurate 146 :=
  sound 146 (.add (.add (.add (.add (.add (.add (.add (.add (.add (.single (.q .pos 32 159)) (.q .neg 78 159)) (.q .pos 32 162)) (.q .neg 80 162)) (.q .pos 32 164)) (.q .neg 82 164)) (.q .pos 32 200)) (.q .neg 106 200)) (.q .pos 32 205)) (.q .neg 110 205)) (fun _ => rfl) (by decide +kernel)
private theorem a147 : Accurate 147 :=
  sound 147 (.add (.add (.add (.add (.add (.add (.add (.add (.add (.single (.q .pos 33 159)) (.q .neg 79 159)) (.q .pos 33 162)) (.q .neg 81 162)) (.q .pos 33 164)) (.q .neg 83 164)) (.q .pos 33 200)) (.q .neg 107 200)) (.q .pos 33 205)) (.q .neg 111 205)) (fun _ => rfl) (by decide +kernel)
private theorem a148 : Accurate 148 :=
  sound 148 (.add (.add (.add (.add (.add (.add (.add (.add (.add (.single (.q .pos 34 165)) (.q .neg 82 165)) (.q .pos 34 168)) (.q .neg 84 168)) (.q .pos 34 173)) (.q .neg 88 173)) (.q .pos 34 206)) (.q .neg 110 206)) (.q .pos 34 208)) (.q .neg 112 208)) (fun _ => rfl) (by decide +kernel)
private theorem a149 : Accurate 149 :=
  sound 149 (.add (.add (.add (.add (.add (.add (.add (.add (.add (.single (.q .pos 35 165)) (.q .neg 83 165)) (.q .pos 35 168)) (.q .neg 85 168)) (.q .pos 35 173)) (.q .neg 89 173)) (.q .pos 35 206)) (.q .neg 111 206)) (.q .pos 35 208)) (.q .neg 113 208)) (fun _ => rfl) (by decide +kernel)
private theorem a150 : Accurate 150 :=
  sound 150 (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.single (.q .pos 36 171)) (.q .neg 86 171)) (.q .pos 36 174)) (.q .neg 88 174)) (.q .pos 36 177)) (.q .neg 90 177)) (.q .pos 36 182)) (.q .neg 94 182)) (.q .pos 36 209)) (.q .neg 112 209)) (.q .pos 36 211)) (.q .neg 114 211)) (fun _ => rfl) (by decide +kernel)
private theorem a151 : Accurate 151 :=
  sound 151 (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.single (.q .pos 37 171)) (.q .neg 87 171)) (.q .pos 37 174)) (.q .neg 89 174)) (.q .pos 37 177)) (.q .neg 91 177)) (.q .pos 37 182)) (.q .neg 95 182)) (.q .pos 37 209)) (.q .neg 113 209)) (.q .pos 37 211)) (.q .neg 115 211)) (fun _ => rfl) (by decide +kernel)
private theorem a152 : Accurate 152 :=
  sound 152 (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.single (.q .pos 38 180)) (.q .neg 92 180)) (.q .pos 38 183)) (.q .neg 94 183)) (.q .pos 38 186)) (.q .neg 96 186)) (.q .pos 38 191)) (.q .neg 100 191)) (.q .pos 38 212)) (.q .neg 114 212)) (.q .pos 38 214)) (.q .neg 116 214)) (fun _ => rfl) (by decide +kernel)
private theorem a153 : Accurate 153 :=
  sound 153 (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.single (.q .pos 39 180)) (.q .neg 93 180)) (.q .pos 39 183)) (.q .neg 95 183)) (.q .pos 39 186)) (.q .neg 97 186)) (.q .pos 39 191)) (.q .neg 101 191)) (.q .pos 39 212)) (.q .neg 115 212)) (.q .pos 39 214)) (.q .neg 117 214)) (fun _ => rfl) (by decide +kernel)
private theorem a154 : Accurate 154 :=
  sound 154 (.add (.add (.add (.add (.add (.add (.add (.add (.add (.single (.q .pos 40 189)) (.q .neg 98 189)) (.q .pos 40 192)) (.q .neg 100 192)) (.q .pos 40 197)) (.q .neg 104 197)) (.q .pos 40 215)) (.q .neg 116 215)) (.q .pos 40 217)) (.q .neg 118 217)) (fun _ => rfl) (by decide +kernel)
private theorem a155 : Accurate 155 :=
  sound 155 (.add (.add (.add (.add (.add (.add (.add (.add (.add (.single (.q .pos 41 189)) (.q .neg 99 189)) (.q .pos 41 192)) (.q .neg 101 192)) (.q .pos 41 197)) (.q .neg 105 197)) (.q .pos 41 215)) (.q .neg 117 215)) (.q .pos 41 217)) (.q .neg 119 217)) (fun _ => rfl) (by decide +kernel)
private theorem a156 : Accurate 156 :=
  sound 156 (.add (.add (.add (.add (.add (.add (.add (.add (.add (.single (.q .pos 42 153)) (.q .neg 74 153)) (.q .pos 42 195)) (.q .neg 102 195)) (.q .pos 42 198)) (.q .neg 104 198)) (.q .pos 42 203)) (.q .neg 108 203)) (.q .pos 42 218)) (.q .neg 118 218)) (fun _ => rfl) (by decide +kernel)
private theorem a157 : Accurate 157 :=
  sound 157 (.add (.add (.add (.add (.add (.add (.add (.add (.add (.single (.q .pos 43 153)) (.q .neg 75 153)) (.q .pos 43 195)) (.q .neg 103 195)) (.q .pos 43 198)) (.q .neg 105 198)) (.q .pos 43 203)) (.q .neg 109 203)) (.q .pos 43 218)) (.q .neg 119 218)) (fun _ => rfl) (by decide +kernel)
private theorem a158 : Accurate 158 :=
  sound 158 (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.single (.q .pos 44 201)) (.q .neg 106 201)) (.q .pos 44 204)) (.q .neg 108 204)) (.q .pos 44 207)) (.q .neg 110 207)) (.q .pos 44 210)) (.q .neg 112 210)) (.q .pos 44 213)) (.q .neg 114 213)) (.q .pos 44 216)) (.q .neg 116 216)) (.q .pos 44 219)) (.q .neg 118 219)) (fun _ => rfl) (by decide +kernel)
private theorem a159 : Accurate 159 :=
  sound 159 (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.single (.q .pos 45 201)) (.q .neg 107 201)) (.q .pos 45 204)) (.q .neg 109 204)) (.q .pos 45 207)) (.q .neg 111 207)) (.q .pos 45 210)) (.q .neg 113 210)) (.q .pos 45 213)) (.q .neg 115 213)) (.q .pos 45 216)) (.q .neg 117 216)) (.q .pos 45 219)) (.q .neg 119 219)) (fun _ => rfl) (by decide +kernel)
private theorem a160 : Accurate 160 :=
  sound 160 (.add (.add (.add (.add (.single (.q .neg 0 121)) (.q .pos 46 121)) (.q .neg 2 122)) (.q .pos 46 122)) (.q .neg 46 220)) (fun _ => rfl) (by decide +kernel)
private theorem a161 : Accurate 161 :=
  sound 161 (.add (.add (.add (.add (.single (.q .neg 1 121)) (.q .pos 47 121)) (.q .neg 3 122)) (.q .pos 47 122)) (.q .neg 47 220)) (fun _ => rfl) (by decide +kernel)
private theorem a162 : Accurate 162 :=
  sound 162 (.add (.add (.add (.add (.single (.q .neg 2 125)) (.q .pos 48 125)) (.q .neg 4 126)) (.q .pos 48 126)) (.q .neg 48 221)) (fun _ => rfl) (by decide +kernel)
private theorem a163 : Accurate 163 :=
  sound 163 (.add (.add (.add (.add (.single (.q .neg 3 125)) (.q .pos 49 125)) (.q .neg 5 126)) (.q .pos 49 126)) (.q .neg 49 221)) (fun _ => rfl) (by decide +kernel)
private theorem a164 : Accurate 164 :=
  sound 164 (.add (.add (.add (.add (.single (.q .neg 4 127)) (.q .pos 50 127)) (.q .neg 6 128)) (.q .pos 50 128)) (.q .neg 50 222)) (fun _ => rfl) (by decide +kernel)
private theorem a165 : Accurate 165 :=
  sound 165 (.add (.add (.add (.add (.single (.q .neg 5 127)) (.q .pos 51 127)) (.q .neg 7 128)) (.q .pos 51 128)) (.q .neg 51 222)) (fun _ => rfl) (by decide +kernel)
private theorem a166 : Accurate 166 :=
  sound 166 (.add (.add (.add (.add (.single (.q .neg 6 129)) (.q .pos 52 129)) (.q .neg 8 130)) (.q .pos 52 130)) (.q .neg 52 223)) (fun _ => rfl) (by decide +kernel)
private theorem a167 : Accurate 167 :=
  sound 167 (.add (.add (.add (.add (.single (.q .neg 7 129)) (.q .pos 53 129)) (.q .neg 9 130)) (.q .pos 53 130)) (.q .neg 53 223)) (fun _ => rfl) (by decide +kernel)
private theorem a168 : Accurate 168 :=
  sound 168 (.add (.add (.add (.add (.single (.q .neg 8 131)) (.q .pos 54 131)) (.q .neg 10 132)) (.q .pos 54 132)) (.q .neg 54 224)) (fun _ => rfl) (by decide +kernel)
private theorem a169 : Accurate 169 :=
  sound 169 (.add (.add (.add (.add (.single (.q .neg 9 131)) (.q .pos 55 131)) (.q .neg 11 132)) (.q .pos 55 132)) (.q .neg 55 224)) (fun _ => rfl) (by decide +kernel)
private theorem a170 : Accurate 170 :=
  sound 170 (.add (.add (.add (.add (.single (.q .neg 10 133)) (.q .pos 56 133)) (.q .neg 12 134)) (.q .pos 56 134)) (.q .neg 56 225)) (fun _ => rfl) (by decide +kernel)
private theorem a171 : Accurate 171 :=
  sound 171 (.add (.add (.add (.add (.single (.q .neg 11 133)) (.q .pos 57 133)) (.q .neg 13 134)) (.q .pos 57 134)) (.q .neg 57 225)) (fun _ => rfl) (by decide +kernel)
private theorem a172 : Accurate 172 :=
  sound 172 (.add (.add (.add (.add (.single (.q .neg 12 135)) (.q .pos 58 135)) (.q .neg 14 136)) (.q .pos 58 136)) (.q .neg 58 226)) (fun _ => rfl) (by decide +kernel)
private theorem a173 : Accurate 173 :=
  sound 173 (.add (.add (.add (.add (.single (.q .neg 13 135)) (.q .pos 59 135)) (.q .neg 15 136)) (.q .pos 59 136)) (.q .neg 59 226)) (fun _ => rfl) (by decide +kernel)
private theorem a174 : Accurate 174 :=
  sound 174 (.add (.add (.add (.add (.single (.q .neg 14 137)) (.q .pos 60 137)) (.q .neg 16 138)) (.q .pos 60 138)) (.q .neg 60 227)) (fun _ => rfl) (by decide +kernel)
private theorem a175 : Accurate 175 :=
  sound 175 (.add (.add (.add (.add (.single (.q .neg 15 137)) (.q .pos 61 137)) (.q .neg 17 138)) (.q .pos 61 138)) (.q .neg 61 227)) (fun _ => rfl) (by decide +kernel)
private theorem a176 : Accurate 176 :=
  sound 176 (.add (.add (.add (.add (.single (.q .neg 16 139)) (.q .pos 62 139)) (.q .neg 18 140)) (.q .pos 62 140)) (.q .neg 62 228)) (fun _ => rfl) (by decide +kernel)
private theorem a177 : Accurate 177 :=
  sound 177 (.add (.add (.add (.add (.single (.q .neg 17 139)) (.q .pos 63 139)) (.q .neg 19 140)) (.q .pos 63 140)) (.q .neg 63 228)) (fun _ => rfl) (by decide +kernel)
private theorem a178 : Accurate 178 :=
  sound 178 (.add (.add (.add (.add (.single (.q .neg 18 141)) (.q .pos 64 141)) (.q .neg 20 142)) (.q .pos 64 142)) (.q .neg 64 229)) (fun _ => rfl) (by decide +kernel)
private theorem a179 : Accurate 179 :=
  sound 179 (.add (.add (.add (.add (.single (.q .neg 19 141)) (.q .pos 65 141)) (.q .neg 21 142)) (.q .pos 65 142)) (.q .neg 65 229)) (fun _ => rfl) (by decide +kernel)
private theorem a180 : Accurate 180 :=
  sound 180 (.add (.add (.add (.add (.single (.q .neg 20 143)) (.q .pos 66 143)) (.q .neg 22 144)) (.q .pos 66 144)) (.q .neg 66 230)) (fun _ => rfl) (by decide +kernel)
private theorem a181 : Accurate 181 :=
  sound 181 (.add (.add (.add (.add (.single (.q .neg 21 143)) (.q .pos 67 143)) (.q .neg 23 144)) (.q .pos 67 144)) (.q .neg 67 230)) (fun _ => rfl) (by decide +kernel)
private theorem a182 : Accurate 182 :=
  sound 182 (.add (.add (.add (.add (.single (.q .neg 22 145)) (.q .pos 68 145)) (.q .neg 24 146)) (.q .pos 68 146)) (.q .neg 68 231)) (fun _ => rfl) (by decide +kernel)
private theorem a183 : Accurate 183 :=
  sound 183 (.add (.add (.add (.add (.single (.q .neg 23 145)) (.q .pos 69 145)) (.q .neg 25 146)) (.q .pos 69 146)) (.q .neg 69 231)) (fun _ => rfl) (by decide +kernel)
private theorem a184 : Accurate 184 :=
  sound 184 (.add (.add (.add (.add (.single (.q .neg 24 147)) (.q .pos 70 147)) (.q .neg 26 148)) (.q .pos 70 148)) (.q .neg 70 232)) (fun _ => rfl) (by decide +kernel)
private theorem a185 : Accurate 185 :=
  sound 185 (.add (.add (.add (.add (.single (.q .neg 25 147)) (.q .pos 71 147)) (.q .neg 27 148)) (.q .pos 71 148)) (.q .neg 71 232)) (fun _ => rfl) (by decide +kernel)
private theorem a186 : Accurate 186 :=
  sound 186 (.add (.add (.add (.add (.single (.q .neg 26 149)) (.q .pos 72 149)) (.q .neg 28 150)) (.q .pos 72 150)) (.q .neg 72 233)) (fun _ => rfl) (by decide +kernel)
private theorem a187 : Accurate 187 :=
  sound 187 (.add (.add (.add (.add (.single (.q .neg 27 149)) (.q .pos 73 149)) (.q .neg 29 150)) (.q .pos 73 150)) (.q .neg 73 233)) (fun _ => rfl) (by decide +kernel)
private theorem a188 : Accurate 188 :=
  sound 188 (.add (.add (.add (.add (.add (.single (.q .neg 0 151)) (.q .pos 74 151)) (.q .neg 30 152)) (.q .pos 74 152)) (.q .neg 42 153)) (.q .pos 74 153)) (fun _ => rfl) (by decide +kernel)
private theorem a189 : Accurate 189 :=
  sound 189 (.add (.add (.add (.add (.add (.single (.q .neg 1 151)) (.q .pos 75 151)) (.q .neg 31 152)) (.q .pos 75 152)) (.q .neg 43 153)) (.q .pos 75 153)) (fun _ => rfl) (by decide +kernel)
private theorem a190 : Accurate 190 :=
  sound 190 (.add (.add (.add (.add (.add (.single (.q .neg 2 154)) (.q .pos 76 154)) (.q .neg 4 155)) (.q .pos 76 155)) (.q .neg 30 156)) (.q .pos 76 156)) (fun _ => rfl) (by decide +kernel)
private theorem a191 : Accurate 191 :=
  sound 191 (.add (.add (.add (.add (.add (.single (.q .neg 3 154)) (.q .pos 77 154)) (.q .neg 5 155)) (.q .pos 77 155)) (.q .neg 31 156)) (.q .pos 77 156)) (fun _ => rfl) (by decide +kernel)
private theorem a192 : Accurate 192 :=
  sound 192 (.add (.add (.add (.add (.add (.single (.q .neg 6 157)) (.q .pos 78 157)) (.q .neg 30 158)) (.q .pos 78 158)) (.q .neg 32 159)) (.q .pos 78 159)) (fun _ => rfl) (by decide +kernel)
private theorem a193 : Accurate 193 :=
  sound 193 (.add (.add (.add (.add (.add (.single (.q .neg 7 157)) (.q .pos 79 157)) (.q .neg 31 158)) (.q .pos 79 158)) (.q .neg 33 159)) (.q .pos 79 159)) (fun _ => rfl) (by decide +kernel)
private theorem a194 : Accurate 194 :=
  sound 194 (.add (.add (.add (.add (.add (.single (.q .neg 8 160)) (.q .pos 80 160)) (.q .neg 10 161)) (.q .pos 80 161)) (.q .neg 32 162)) (.q .pos 80 162)) (fun _ => rfl) (by decide +kernel)
private theorem a195 : Accurate 195 :=
  sound 195 (.add (.add (.add (.add (.add (.single (.q .neg 9 160)) (.q .pos 81 160)) (.q .neg 11 161)) (.q .pos 81 161)) (.q .neg 33 162)) (.q .pos 81 162)) (fun _ => rfl) (by decide +kernel)
private theorem a196 : Accurate 196 :=
  sound 196 (.add (.add (.add (.add (.add (.single (.q .neg 10 163)) (.q .pos 82 163)) (.q .neg 32 164)) (.q .pos 82 164)) (.q .neg 34 165)) (.q .pos 82 165)) (fun _ => rfl) (by decide +kernel)
private theorem a197 : Accurate 197 :=
  sound 197 (.add (.add (.add (.add (.add (.single (.q .neg 11 163)) (.q .pos 83 163)) (.q .neg 33 164)) (.q .pos 83 164)) (.q .neg 35 165)) (.q .pos 83 165)) (fun _ => rfl) (by decide +kernel)
private theorem a198 : Accurate 198 :=
  sound 198 (.add (.add (.add (.add (.add (.single (.q .neg 12 166)) (.q .pos 84 166)) (.q .neg 14 167)) (.q .pos 84 167)) (.q .neg 34 168)) (.q .pos 84 168)) (fun _ => rfl) (by decide +kernel)
private theorem a199 : Accurate 199 :=
  sound 199 (.add (.add (.add (.add (.add (.single (.q .neg 13 166)) (.q .pos 85 166)) (.q .neg 15 167)) (.q .pos 85 167)) (.q .neg 35 168)) (.q .pos 85 168)) (fun _ => rfl) (by decide +kernel)
private theorem a200 : Accurate 200 :=
  sound 200 (.add (.add (.add (.add (.add (.single (.q .neg 14 169)) (.q .pos 86 169)) (.q .neg 16 170)) (.q .pos 86 170)) (.q .neg 36 171)) (.q .pos 86 171)) (fun _ => rfl) (by decide +kernel)
private theorem a201 : Accurate 201 :=
  sound 201 (.add (.add (.add (.add (.add (.single (.q .neg 15 169)) (.q .pos 87 169)) (.q .neg 17 170)) (.q .pos 87 170)) (.q .neg 37 171)) (.q .pos 87 171)) (fun _ => rfl) (by decide +kernel)
private theorem a202 : Accurate 202 :=
  sound 202 (.add (.add (.add (.add (.add (.single (.q .neg 14 172)) (.q .pos 88 172)) (.q .neg 34 173)) (.q .pos 88 173)) (.q .neg 36 174)) (.q .pos 88 174)) (fun _ => rfl) (by decide +kernel)
private theorem a203 : Accurate 203 :=
  sound 203 (.add (.add (.add (.add (.add (.single (.q .neg 15 172)) (.q .pos 89 172)) (.q .neg 35 173)) (.q .pos 89 173)) (.q .neg 37 174)) (.q .pos 89 174)) (fun _ => rfl) (by decide +kernel)
private theorem a204 : Accurate 204 :=
  sound 204 (.add (.add (.add (.add (.add (.single (.q .neg 16 175)) (.q .pos 90 175)) (.q .neg 18 176)) (.q .pos 90 176)) (.q .neg 36 177)) (.q .pos 90 177)) (fun _ => rfl) (by decide +kernel)
private theorem a205 : Accurate 205 :=
  sound 205 (.add (.add (.add (.add (.add (.single (.q .neg 17 175)) (.q .pos 91 175)) (.q .neg 19 176)) (.q .pos 91 176)) (.q .neg 37 177)) (.q .pos 91 177)) (fun _ => rfl) (by decide +kernel)
private theorem a206 : Accurate 206 :=
  sound 206 (.add (.add (.add (.add (.add (.single (.q .neg 18 178)) (.q .pos 92 178)) (.q .neg 20 179)) (.q .pos 92 179)) (.q .neg 38 180)) (.q .pos 92 180)) (fun _ => rfl) (by decide +kernel)
private theorem a207 : Accurate 207 :=
  sound 207 (.add (.add (.add (.add (.add (.single (.q .neg 19 178)) (.q .pos 93 178)) (.q .neg 21 179)) (.q .pos 93 179)) (.q .neg 39 180)) (.q .pos 93 180)) (fun _ => rfl) (by decide +kernel)
private theorem a208 : Accurate 208 :=
  sound 208 (.add (.add (.add (.add (.add (.single (.q .neg 18 181)) (.q .pos 94 181)) (.q .neg 36 182)) (.q .pos 94 182)) (.q .neg 38 183)) (.q .pos 94 183)) (fun _ => rfl) (by decide +kernel)
private theorem a209 : Accurate 209 :=
  sound 209 (.add (.add (.add (.add (.add (.single (.q .neg 19 181)) (.q .pos 95 181)) (.q .neg 37 182)) (.q .pos 95 182)) (.q .neg 39 183)) (.q .pos 95 183)) (fun _ => rfl) (by decide +kernel)
private theorem a210 : Accurate 210 :=
  sound 210 (.add (.add (.add (.add (.add (.single (.q .neg 20 184)) (.q .pos 96 184)) (.q .neg 22 185)) (.q .pos 96 185)) (.q .neg 38 186)) (.q .pos 96 186)) (fun _ => rfl) (by decide +kernel)
private theorem a211 : Accurate 211 :=
  sound 211 (.add (.add (.add (.add (.add (.single (.q .neg 21 184)) (.q .pos 97 184)) (.q .neg 23 185)) (.q .pos 97 185)) (.q .neg 39 186)) (.q .pos 97 186)) (fun _ => rfl) (by decide +kernel)
private theorem a212 : Accurate 212 :=
  sound 212 (.add (.add (.add (.add (.add (.single (.q .neg 22 187)) (.q .pos 98 187)) (.q .neg 24 188)) (.q .pos 98 188)) (.q .neg 40 189)) (.q .pos 98 189)) (fun _ => rfl) (by decide +kernel)
private theorem a213 : Accurate 213 :=
  sound 213 (.add (.add (.add (.add (.add (.single (.q .neg 23 187)) (.q .pos 99 187)) (.q .neg 25 188)) (.q .pos 99 188)) (.q .neg 41 189)) (.q .pos 99 189)) (fun _ => rfl) (by decide +kernel)
private theorem a214 : Accurate 214 :=
  sound 214 (.add (.add (.add (.add (.add (.single (.q .neg 22 190)) (.q .pos 100 190)) (.q .neg 38 191)) (.q .pos 100 191)) (.q .neg 40 192)) (.q .pos 100 192)) (fun _ => rfl) (by decide +kernel)
private theorem a215 : Accurate 215 :=
  sound 215 (.add (.add (.add (.add (.add (.single (.q .neg 23 190)) (.q .pos 101 190)) (.q .neg 39 191)) (.q .pos 101 191)) (.q .neg 41 192)) (.q .pos 101 192)) (fun _ => rfl) (by decide +kernel)
private theorem a216 : Accurate 216 :=
  sound 216 (.add (.add (.add (.add (.add (.single (.q .neg 26 193)) (.q .pos 102 193)) (.q .neg 28 194)) (.q .pos 102 194)) (.q .neg 42 195)) (.q .pos 102 195)) (fun _ => rfl) (by decide +kernel)
private theorem a217 : Accurate 217 :=
  sound 217 (.add (.add (.add (.add (.add (.single (.q .neg 27 193)) (.q .pos 103 193)) (.q .neg 29 194)) (.q .pos 103 194)) (.q .neg 43 195)) (.q .pos 103 195)) (fun _ => rfl) (by decide +kernel)
private theorem a218 : Accurate 218 :=
  sound 218 (.add (.add (.add (.add (.add (.single (.q .neg 26 196)) (.q .pos 104 196)) (.q .neg 40 197)) (.q .pos 104 197)) (.q .neg 42 198)) (.q .pos 104 198)) (fun _ => rfl) (by decide +kernel)
private theorem a219 : Accurate 219 :=
  sound 219 (.add (.add (.add (.add (.add (.single (.q .neg 27 196)) (.q .pos 105 196)) (.q .neg 41 197)) (.q .pos 105 197)) (.q .neg 43 198)) (.q .pos 105 198)) (fun _ => rfl) (by decide +kernel)
private theorem a220 : Accurate 220 :=
  sound 220 (.add (.add (.add (.add (.add (.single (.q .neg 30 199)) (.q .pos 106 199)) (.q .neg 32 200)) (.q .pos 106 200)) (.q .neg 44 201)) (.q .pos 106 201)) (fun _ => rfl) (by decide +kernel)
private theorem a221 : Accurate 221 :=
  sound 221 (.add (.add (.add (.add (.add (.single (.q .neg 31 199)) (.q .pos 107 199)) (.q .neg 33 200)) (.q .pos 107 200)) (.q .neg 45 201)) (.q .pos 107 201)) (fun _ => rfl) (by decide +kernel)
private theorem a222 : Accurate 222 :=
  sound 222 (.add (.add (.add (.add (.add (.single (.q .neg 30 202)) (.q .pos 108 202)) (.q .neg 42 203)) (.q .pos 108 203)) (.q .neg 44 204)) (.q .pos 108 204)) (fun _ => rfl) (by decide +kernel)
private theorem a223 : Accurate 223 :=
  sound 223 (.add (.add (.add (.add (.add (.single (.q .neg 31 202)) (.q .pos 109 202)) (.q .neg 43 203)) (.q .pos 109 203)) (.q .neg 45 204)) (.q .pos 109 204)) (fun _ => rfl) (by decide +kernel)
private theorem a224 : Accurate 224 :=
  sound 224 (.add (.add (.add (.add (.add (.single (.q .neg 32 205)) (.q .pos 110 205)) (.q .neg 34 206)) (.q .pos 110 206)) (.q .neg 44 207)) (.q .pos 110 207)) (fun _ => rfl) (by decide +kernel)
private theorem a225 : Accurate 225 :=
  sound 225 (.add (.add (.add (.add (.add (.single (.q .neg 33 205)) (.q .pos 111 205)) (.q .neg 35 206)) (.q .pos 111 206)) (.q .neg 45 207)) (.q .pos 111 207)) (fun _ => rfl) (by decide +kernel)
private theorem a226 : Accurate 226 :=
  sound 226 (.add (.add (.add (.add (.add (.single (.q .neg 34 208)) (.q .pos 112 208)) (.q .neg 36 209)) (.q .pos 112 209)) (.q .neg 44 210)) (.q .pos 112 210)) (fun _ => rfl) (by decide +kernel)
private theorem a227 : Accurate 227 :=
  sound 227 (.add (.add (.add (.add (.add (.single (.q .neg 35 208)) (.q .pos 113 208)) (.q .neg 37 209)) (.q .pos 113 209)) (.q .neg 45 210)) (.q .pos 113 210)) (fun _ => rfl) (by decide +kernel)
private theorem a228 : Accurate 228 :=
  sound 228 (.add (.add (.add (.add (.add (.single (.q .neg 36 211)) (.q .pos 114 211)) (.q .neg 38 212)) (.q .pos 114 212)) (.q .neg 44 213)) (.q .pos 114 213)) (fun _ => rfl) (by decide +kernel)
private theorem a229 : Accurate 229 :=
  sound 229 (.add (.add (.add (.add (.add (.single (.q .neg 37 211)) (.q .pos 115 211)) (.q .neg 39 212)) (.q .pos 115 212)) (.q .neg 45 213)) (.q .pos 115 213)) (fun _ => rfl) (by decide +kernel)
private theorem a230 : Accurate 230 :=
  sound 230 (.add (.add (.add (.add (.add (.single (.q .neg 38 214)) (.q .pos 116 214)) (.q .neg 40 215)) (.q .pos 116 215)) (.q .neg 44 216)) (.q .pos 116 216)) (fun _ => rfl) (by decide +kernel)
private theorem a231 : Accurate 231 :=
  sound 231 (.add (.add (.add (.add (.add (.single (.q .neg 39 214)) (.q .pos 117 214)) (.q .neg 41 215)) (.q .pos 117 215)) (.q .neg 45 216)) (.q .pos 117 216)) (fun _ => rfl) (by decide +kernel)
private theorem a232 : Accurate 232 :=
  sound 232 (.add (.add (.add (.add (.add (.single (.q .neg 40 217)) (.q .pos 118 217)) (.q .neg 42 218)) (.q .pos 118 218)) (.q .neg 44 219)) (.q .pos 118 219)) (fun _ => rfl) (by decide +kernel)
private theorem a233 : Accurate 233 :=
  sound 233 (.add (.add (.add (.add (.add (.single (.q .neg 41 217)) (.q .pos 119 217)) (.q .neg 43 218)) (.q .pos 119 218)) (.q .neg 45 219)) (.q .pos 119 219)) (fun _ => rfl) (by decide +kernel)
private theorem allRows (i : I) : Accurate i := by
  fin_cases i
  · exact a0
  · exact a1
  · exact a2
  · exact a3
  · exact a4
  · exact a5
  · exact a6
  · exact a7
  · exact a8
  · exact a9
  · exact a10
  · exact a11
  · exact a12
  · exact a13
  · exact a14
  · exact a15
  · exact a16
  · exact a17
  · exact a18
  · exact a19
  · exact a20
  · exact a21
  · exact a22
  · exact a23
  · exact a24
  · exact a25
  · exact a26
  · exact a27
  · exact a28
  · exact a29
  · exact a30
  · exact a31
  · exact a32
  · exact a33
  · exact a34
  · exact a35
  · exact a36
  · exact a37
  · exact a38
  · exact a39
  · exact a40
  · exact a41
  · exact a42
  · exact a43
  · exact a44
  · exact a45
  · exact a46
  · exact a47
  · exact a48
  · exact a49
  · exact a50
  · exact a51
  · exact a52
  · exact a53
  · exact a54
  · exact a55
  · exact a56
  · exact a57
  · exact a58
  · exact a59
  · exact a60
  · exact a61
  · exact a62
  · exact a63
  · exact a64
  · exact a65
  · exact a66
  · exact a67
  · exact a68
  · exact a69
  · exact a70
  · exact a71
  · exact a72
  · exact a73
  · exact a74
  · exact a75
  · exact a76
  · exact a77
  · exact a78
  · exact a79
  · exact a80
  · exact a81
  · exact a82
  · exact a83
  · exact a84
  · exact a85
  · exact a86
  · exact a87
  · exact a88
  · exact a89
  · exact a90
  · exact a91
  · exact a92
  · exact a93
  · exact a94
  · exact a95
  · exact a96
  · exact a97
  · exact a98
  · exact a99
  · exact a100
  · exact a101
  · exact a102
  · exact a103
  · exact a104
  · exact a105
  · exact a106
  · exact a107
  · exact a108
  · exact a109
  · exact a110
  · exact a111
  · exact a112
  · exact a113
  · exact a114
  · exact a115
  · exact a116
  · exact a117
  · exact a118
  · exact a119
  · exact a120
  · exact a121
  · exact a122
  · exact a123
  · exact a124
  · exact a125
  · exact a126
  · exact a127
  · exact a128
  · exact a129
  · exact a130
  · exact a131
  · exact a132
  · exact a133
  · exact a134
  · exact a135
  · exact a136
  · exact a137
  · exact a138
  · exact a139
  · exact a140
  · exact a141
  · exact a142
  · exact a143
  · exact a144
  · exact a145
  · exact a146
  · exact a147
  · exact a148
  · exact a149
  · exact a150
  · exact a151
  · exact a152
  · exact a153
  · exact a154
  · exact a155
  · exact a156
  · exact a157
  · exact a158
  · exact a159
  · exact a160
  · exact a161
  · exact a162
  · exact a163
  · exact a164
  · exact a165
  · exact a166
  · exact a167
  · exact a168
  · exact a169
  · exact a170
  · exact a171
  · exact a172
  · exact a173
  · exact a174
  · exact a175
  · exact a176
  · exact a177
  · exact a178
  · exact a179
  · exact a180
  · exact a181
  · exact a182
  · exact a183
  · exact a184
  · exact a185
  · exact a186
  · exact a187
  · exact a188
  · exact a189
  · exact a190
  · exact a191
  · exact a192
  · exact a193
  · exact a194
  · exact a195
  · exact a196
  · exact a197
  · exact a198
  · exact a199
  · exact a200
  · exact a201
  · exact a202
  · exact a203
  · exact a204
  · exact a205
  · exact a206
  · exact a207
  · exact a208
  · exact a209
  · exact a210
  · exact a211
  · exact a212
  · exact a213
  · exact a214
  · exact a215
  · exact a216
  · exact a217
  · exact a218
  · exact a219
  · exact a220
  · exact a221
  · exact a222
  · exact a223
  · exact a224
  · exact a225
  · exact a226
  · exact a227
  · exact a228
  · exact a229
  · exact a230
  · exact a231
  · exact a232
  · exact a233

theorem residual : ‖F mid‖ ≤ 1/10^75 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro i
  rw [Real.norm_eq_abs]
  exact (allRows i).1

theorem remainder {x z : Z} (hx : x ∈ box) (hz : z ∈ box) :
    ‖F x - F z - J (x-z)‖ ≤ 1/10^55 * ‖x-z‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs]
  exact (allRows i).2 hx hz
#print axioms residual
#print axioms remainder
end Cover23.Newton
