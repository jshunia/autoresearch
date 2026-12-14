#!/bin/sh
set -eu
g++ -O3 -std=c++17 b37.cpp -o b37
g++ -O3 -std=c++17 b37-d3.cpp -o b37-d3
Q="2 13 29 41 43 127"
QX="$Q 211 337 379 421"
QY="$QX 547 673 757 883 1009"
IDS=0,4,7,11,12,18,21,22,23,26,100,102,122,302
python3 h37.py $Q >h37.in
python3 h37.py $QX >h37x.in
python3 h37.py $QY >h37y.in
./b37-d3 $QX >d3x-neighbors.out
python3 d3-blocks.py d3x-neighbors.out >d3x-blocks.txt
./b37 h37x.in 11 17 19 <d3x-blocks.txt >o37-d3x 2>log37-d3x
./b37 h37x.in 13 <d3x-blocks.txt >o37-d3-13guard 2>log37-d3-13guard
python3 d7.py $Q >d7-blocks.txt
./b37 h37.in 11 17 19 <d7-blocks.txt >o37-d7 2>log37-d7
./b37 h37.in 13 <d7-blocks.txt >o37-d7-13guard 2>log37-d7-13guard
ONLY=$IDS python3 d7.py $QX >d7x-blocks.txt
./b37 h37x.in 11 17 19 <d7x-blocks.txt >o37-d7x 2>log37-d7x
ONLY=0,100,102,302 python3 d7.py $QY >d7y-blocks.txt
./b37 h37y.in 11 <d7y-blocks.txt >o37-d7y 2>log37-d7y
ONLY=$IDS python3 d7.py $QY >d7y-13guard-blocks.txt
./b37 h37y.in 13 <d7y-13guard-blocks.txt >o37-d7y-13guard 2>log37-d7y-13guard
